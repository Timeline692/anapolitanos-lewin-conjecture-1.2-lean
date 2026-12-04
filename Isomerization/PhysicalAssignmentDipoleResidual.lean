import Isomerization.OccupationDipoleResidual
import Isomerization.OccupationProductEnergy
import Isomerization.GroundDipoleSourceTail

open MeasureTheory Set Filter Metric
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- The dipole part of the Coulomb cross potential on one assignment cell. -/
def assignmentDipoleTerm (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (c : Bool → Spatial) (r : ℝ) (e : Spatial) (σ : Fin n → Bool) (x : Positions n) : ℝ :=
  let p := electronicClusterFinSplit (electronicRegionIndices (some ∘ σ) false) x
  clusterCrossDipoleTerm m Y ν (c false) (c true) r e p.1 p.2

/-- Spin-summed sixth moment controlling the assigned neutral dipole error. -/
def assignmentPhysicalSixthMoment (hn : 0 < n) (c : Bool → Spatial) (B : ℝ)
    (u : FermionAmbientL2 n) : ℝ :=
  B ^ 6 * ‖u‖ ^ 2 + ∑ s : Spins n, ∫ x, farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2

/-- The actual assigned neutral dipole error is a physical spinor
with norm bounded by the square root of the spin-summed sixth moment. -/
theorem exists_neutralDipoleResidual_ambient_on_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r : ℝ} (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) (u : FermionAmbientL2 n)
    (hsupp : ∀ s, ∀ᵐ x, u s x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hmom : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2)) :
    ∃ v : FermionAmbientL2 n,
      (∀ s, (v s : Positions n → ℂ) =ᵐ[volume] fun x =>
        ((clusterSectorCrossPotential m Y ν R c q x - assignmentDipoleTerm m Y ν c r e σ x : ℝ) : ℂ) *
          u s x) ∧
      ‖v‖ ≤ (128 * ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons / r ^ 4) *
        Real.sqrt (assignmentPhysicalSixthMoment hn c B u) := by
  choose v hv hbound using fun s : Spins n =>
    exists_neutralDipoleResidual_L2_on_assignment m Y ν hn c q hneutral hr hNear hBR e he hsep
      hY σ hσ (u s) (hsupp s) (hmom s)
  let V : FermionAmbientL2 n := WithLp.toLp 2 v
  let K := 128 * ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons / r ^ 4
  let M (s : Spins n) := B ^ 6 * ‖u s‖ ^ 2 + ∫ x, farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM (s : Spins n) : 0 ≤ M s := by
    exact add_nonneg (by positivity) (integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _))
  have htotal : (∑ s, M s) = assignmentPhysicalSixthMoment hn c B u := by
    simp only [M, Finset.sum_add_distrib, ← Finset.mul_sum, assignmentPhysicalSixthMoment,
      PiLp.norm_sq_eq_of_L2]
  refine ⟨V, hv, ?_⟩
  change ‖V‖ ≤ K * Real.sqrt (assignmentPhysicalSixthMoment hn c B u)
  rw [← htotal]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun s _ => hM s), Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => by
    rw [← Real.sq_sqrt (hM s), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (Real.sqrt_nonneg _))).mpr (hbound s)

/-- The nuclear part of a fragment dipole in the coordinates centered at c. -/
def fragmentNuclearDipoleAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (a : Bool) (c : Spatial) : Spatial :=
  ∑ j : Fin (nuclearFragment m ν a).nuclei,
    ((nuclearFragment m ν a).charge j : ℝ) • ((nuclearFragmentConfiguration m Y ν a).val j - c)

theorem fragmentChargeDipole_eq_nuclear_sub_electrons (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (a : Bool) (c : Spatial) (x : Positions n) :
    chargeDipole (fragmentPointCharge m ν a)
      (fun j => fragmentChargePosition m Y ν a x j - c) =
      fragmentNuclearDipoleAt m Y ν a c - ∑ i, (x i - c) := by
  simp [chargeDipole, Fintype.sum_sum_type, fragmentPointCharge, fragmentChargePosition,
    fragmentNuclearDipoleAt, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]

theorem clusterCrossDipoleTerm_eq_electronicDipoleInteraction (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b) (c₁ c₂ e : Spatial) (r : ℝ)
    (ha : a = (nuclearFragment m ν false).electrons) (hb : b = (nuclearFragment m ν true).electrons) :
    clusterCrossDipoleTerm m Y ν c₁ c₂ r e x y =
      electronicDipoleInteraction e (fragmentNuclearDipoleAt m Y ν false c₁)
        (fragmentNuclearDipoleAt m Y ν true c₂) ((fun i => x i - c₁), (fun j => y j - c₂)) / r ^ 3 := by
  rw [clusterCrossDipoleTerm_eq_dipoleDipoleCoefficient m Y ν x y c₁ c₂ e r ha hb,
    fragmentChargeDipole_eq_nuclear_sub_electrons, fragmentChargeDipole_eq_nuclear_sub_electrons]
  rfl

theorem electronicClusterFinSplit_sub_assignment_centers (σ : Fin n → Bool)
    (c : Bool → Spatial) (x : Positions n) :
    let S := electronicRegionIndices (some ∘ σ) false
    electronicClusterFinSplit S (x - fun i => c (σ i)) =
      ((fun i => (electronicClusterFinSplit S x).1 i - c false),
        (fun j => (electronicClusterFinSplit S x).2 j - c true)) := by
  let S := electronicRegionIndices (some ∘ σ) false
  change electronicClusterFinSplit S (x - fun i => c (σ i)) = _
  apply Prod.ext
  · funext i
    let j := (clusterInsideIndex S).symm i
    have hj : σ j.val = false := by
      simpa only [S, mem_electronicRegionIndices, Function.comp_apply, Option.some.injEq] using j.property
    have hji : clusterInsideIndex S j = i := Equiv.apply_symm_apply (clusterInsideIndex S) i
    simp only [← hji, electronicClusterFinSplit_left, Pi.sub_apply, hj]
    exact (congrArg (fun v => v - c false) (electronicClusterFinSplit_left S x j)).symm
  · funext i
    let j := (clusterOutsideIndex S).symm i
    have hj' : σ j.val ≠ false := by
      simpa only [S, mem_electronicRegionIndices, Function.comp_apply, Option.some.injEq] using j.property
    have hj : σ j.val = true := by cases h : σ j.val <;> simp_all
    have hji : clusterOutsideIndex S j = i := Equiv.apply_symm_apply (clusterOutsideIndex S) i
    simp only [← hji, electronicClusterFinSplit_right, Pi.sub_apply, hj]
    exact (congrArg (fun v => v - c true) (electronicClusterFinSplit_right S x j)).symm

/-- Identification of the assigned dipole term with the unscaled electronic
double-dipole multiplier in the two translated fragment frames. -/
theorem assignmentDipoleTerm_eq_electronicDipoleInteraction (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (hneutral : ∀ a, (clusterAssignmentAllocation σ).val a = (nuclearFragment m ν a).electrons)
    (c : Bool → Spatial) (r : ℝ) (e : Spatial) (x : Positions n) :
    let S := electronicRegionIndices (some ∘ σ) false
    assignmentDipoleTerm m Y ν c r e σ x =
      electronicDipoleInteraction e (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true))
        (electronicClusterFinSplit S (x - fun i => c (σ i))) / r ^ 3 := by
  let S := electronicRegionIndices (some ∘ σ) false
  have ha : S.card = (nuclearFragment m ν false).electrons :=
    (electronicRegionIndices_some_comp_card σ false).trans (hneutral false)
  have hb : n - S.card = (nuclearFragment m ν true).electrons := by
    rw [← clusterComplementCard S, ← electronicRegionIndices_bool_true_eq_compl]
    exact (electronicRegionIndices_some_comp_card σ true).trans (hneutral true)
  simp only [assignmentDipoleTerm, electronicClusterFinSplit_sub_assignment_centers]
  exact clusterCrossDipoleTerm_eq_electronicDipoleInteraction m Y ν _ _ _ _ e r ha hb

/-- The cross potential on the physical ambient space, restricted by the
same occupation-sector multiplier used in the fermionic form. -/
def ambientAssignmentCrossOperator (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  ambientBoundedMultiplier (clusterSectorCrossPotential m Y ν R c q)
    (clusterSectorCrossPotential_measurable m Y ν R c q).aestronglyMeasurable
    (B := clusterCrossNormBound m n d)
    (fun x => by simpa only [Real.norm_eq_abs] using clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY x)

theorem ambientAssignmentCrossOperator_ae (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (u : FermionAmbientL2 n) (s : Spins n) :
    (ambientAssignmentCrossOperator m Y ν hd c q hsep hY u s : Positions n → ℂ) =ᵐ[volume]
      fun x => clusterSectorCrossPotential m Y ν R c q x • u s x :=
  ambientBoundedMultiplier_ae _ _ _ u s

/-- Exact cutoff scaling of the ambient physical double-dipole source. -/
theorem assignmentDipole_cutoff_source_ae (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (σ : Fin n → Bool)
    (hneutral : ∀ a, (clusterAssignmentAllocation σ).val a = (nuclearFragment m ν a).electrons)
    (c : Bool → Spatial) (r : ℝ) (e : Spatial) (R₀ : ℝ) (u w : FermionAmbientL2 n)
    (hw : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] fun x =>
      electronicDipoleInteraction e (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true))
        (electronicClusterFinSplit (electronicRegionIndices (some ∘ σ) false) (x - fun i => c (σ i))) •
        u s x)
    (s : Spins n) :
    let T := ambientScaledProductBallCutoff (fun i => c (σ i)) R₀
    (((((r ^ 3)⁻¹ : ℝ) : ℂ) • T w) s : Positions n → ℂ) =ᵐ[volume] fun x =>
      assignmentDipoleTerm m Y ν c r e σ x • T u s x := by
  let T := ambientScaledProductBallCutoff (fun i => c (σ i)) R₀
  let d : ℂ := ((r ^ 3)⁻¹ : ℝ)
  change ((d • T w s : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul d (T w s),
    ambientScaledProductBallCutoff_ae (fun i => c (σ i)) R₀ u s,
    ambientScaledProductBallCutoff_ae (fun i => c (σ i)) R₀ w s, hw s] with x h₀ h₁ h₂ h₃
  rw [h₀, Pi.smul_apply, h₂, h₃, h₁, assignmentDipoleTerm_eq_electronicDipoleInteraction m Y ν σ hneutral]
  simp only [d, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_pow, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

/-- The localized physical cross source differs from the localized,
rescaled dipole source by the spin-summed sixth-moment residual. -/
private theorem farthestClusterDistance_continuous (c : Bool → Spatial) (hn : 0 < n) :
    Continuous (fun x : Positions n => farthestClusterDistance c x hn) := by
  unfold farthestClusterDistance nearestClusterDistance
  exact Continuous.finset_sup'_apply _ fun i _ => Continuous.finset_inf'_apply _ fun j _ =>
    (continuous_apply i).dist continuous_const

theorem norm_ambientAssignmentCross_cutoff_sub_dipole_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r d : ℝ} (hR : 0 < R) (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R) (hd : 0 < d)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hsepD : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) (u w : FermionAmbientL2 n)
    (hw : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] fun x =>
      electronicDipoleInteraction e (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true))
        (electronicClusterFinSplit (electronicRegionIndices (some ∘ σ) false) (x - fun i => c (σ i))) •
        u s x)
    (hmom : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2)) :
    let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * R)
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsepD (fun j => (hY j).trans hBR)
    ‖V (T u) - (((r ^ 3)⁻¹ : ℝ) : ℂ) • T w‖ ≤
      (128 * ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons / r ^ 4) *
        Real.sqrt (assignmentPhysicalSixthMoment hn c B u) := by
  let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * R)
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsepD (fun j => (hY j).trans hBR)
  let d' : ℂ := ((r ^ 3)⁻¹ : ℝ)
  have hTR : 0 < 8 * R := by positivity
  have hsupp (s : Spins n) : ∀ᵐ x, T u s x ≠ 0 → x ∈ clusterAssignmentCell R c σ := by
    filter_upwards [ambientScaledProductBallCutoff_ae (fun i => c (σ i)) (8 * R) u s] with x hx hne
    have hx' : scaledProductBallCutoff (fun i => c (σ i)) (8 * R) x ≠ 0 := fun hz =>
      hne (by rw [hx, hz, zero_smul])
    intro i
    have hp := scaledProductBallCutoff_nonzero (fun i => c (σ i)) x hTR hx' i
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] using hp
  have hnorm (s : Spins n) : ∀ᵐ x, ‖T u s x‖ ^ 2 ≤ ‖u s x‖ ^ 2 := by
    filter_upwards [ambientScaledProductBallCutoff_ae (fun i => c (σ i)) (8 * R) u s] with x hx
    rw [hx, norm_smul, mul_pow]
    simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (scaledProductBallCutoff_norm_le_one _ _ _))
      (sq_nonneg (‖u s x‖))
  have hpoint (s : Spins n) : ∀ᵐ x,
      farthestClusterDistance c x hn ^ 6 * ‖T u s x‖ ^ 2 ≤ farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2 :=
    (hnorm s).mono fun x hx => mul_le_mul_of_nonneg_left hx (by positivity)
  have hmeas : Measurable (fun x => farthestClusterDistance c x hn) :=
    (farthestClusterDistance_continuous c hn).measurable
  have hcutmom (s : Spins n) : Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖T u s x‖ ^ 2) :=
    (hmom s).mono' ((hmeas.pow_const 6).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (T u s)).norm.pow 2))
      ((hpoint s).mono fun x hx => by rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))])
  obtain ⟨v, hv, hbound⟩ := exists_neutralDipoleResidual_ambient_on_assignment m Y ν hn c q hneutral
    hr hNear hBR e he hsep hY σ hσ (T u) hsupp hcutmom
  have hvEq : V (T u) - d' • T w = v := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    have hDip := assignmentDipole_cutoff_source_ae m Y ν σ (fun a => (congrArg (fun q' => q'.val a) hσ).trans
      (hneutral a)) c r e (8 * R) u w hw s
    filter_upwards [Lp.coeFn_sub (V (T u) s) ((d' • T w) s), ambientAssignmentCrossOperator_ae m Y ν hd c q hsepD
      (fun j => (hY j).trans hBR) (T u) s, hDip, hv s] with x h₀ h₁ h₂ h₃
    change (V (T u) s - (d' • T w) s) x = v s x
    rw [h₀, Pi.sub_apply, show V (T u) s x = _ from h₁, show ((d' • T w) s) x = _ from h₂, h₃]
    simp only [Complex.real_smul, Complex.ofReal_sub, sub_mul]
    rfl
  have hM : assignmentPhysicalSixthMoment hn c B (T u) ≤ assignmentPhysicalSixthMoment hn c B u := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_ambientScaledProductBallCutoff_apply_le _ _ u)) (by positivity)
    · exact Finset.sum_le_sum fun s _ => integral_mono_ae (hcutmom s) (hmom s) (hpoint s)
  change ‖V (T u) - d' • T w‖ ≤ _
  rw [hvEq]
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (by positivity))

end Isomerization
