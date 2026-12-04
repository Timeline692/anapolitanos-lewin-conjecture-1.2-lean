import Isomerization.PhysicalAssignmentDipoleResidual
import Isomerization.ClosedFragmentTranslation

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1800000

variable {n : ℕ}

/-- A ground product in the physical assignment, translated from its two body frames. -/
def assignmentGroundProduct (σ : Fin n → Bool) (c : Bool → Spatial)
    (u : sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)) :
    FermionAmbientL2 n :=
  let S := electronicRegionIndices (some ∘ σ) false
  spinorAmbientProduct S (translateFermionL2 S.card (c false) (formEmbedding S.card u)).val
    (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card) v)).val

theorem assignmentGroundProduct_ae (σ : Fin n → Bool) (c : Bool → Spatial)
    (u : sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (s : Spins n) :
    let S := electronicRegionIndices (some ∘ σ) false
    (assignmentGroundProduct σ c u v s : Positions n → ℂ) =ᵐ[volume] fun x =>
      let p := electronicClusterFinSplit S (x - fun i => c (σ i))
      let t := electronicClusterSpinSplit S s
      u.val (t.1, none) p.1 * v.val (t.2, none) p.2 := by
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  let t := electronicClusterSpinSplit S s
  let A := (translateFermionL2 S.card (c false) (formEmbedding S.card u)).val
  let B := (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card) v)).val
  have hA : (A t.1 : Positions S.card → ℂ) =ᵐ[volume]
      fun x => u.val (t.1, none) (x - fun _ => c false) := by
    simpa only [sub_eq_add_neg] using translateComponentL2_ae S.card (c false) (u.val (t.1, none))
  have hB : (B t.2 : Positions (n - S.card) → ℂ) =ᵐ[volume]
      fun x => v.val (t.2, none) (x - fun _ => c true) := by
    simpa only [sub_eq_add_neg] using translateComponentL2_ae (n - S.card) (c true) (v.val (t.2, none))
  have hE : MeasurePreserving E volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact measurePreserving_electronicClusterFinSplit S
  have hl := hE.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Positions S.card)))
      (ν := (volume : Measure (Positions (n - S.card))))).ae hA)
  have hr := hE.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Positions S.card)))
      (ν := (volume : Measure (Positions (n - S.card))))).ae hB)
  filter_upwards [spinorAmbientProduct_ae S A B s, hl, hr] with x hp hx hy
  change A t.1 (E x).1 = _ at hx
  change B t.2 (E x).2 = _ at hy
  rw [show assignmentGroundProduct σ c u v s x =
    A t.1 (E x).1 * B t.2 (E x).2 from hp]
  rw [hx, hy]
  change u.val (t.1, none) ((E x).1 - fun _ => c false) *
    v.val (t.2, none) ((E x).2 - fun _ => c true) =
      u.val (t.1, none) (electronicClusterFinSplit S (x - fun i => c (σ i))).1 *
        v.val (t.2, none) (electronicClusterFinSplit S (x - fun i => c (σ i))).2
  rw [electronicClusterFinSplit_sub_assignment_centers]
  rfl

private theorem ambient_sum_ae {ι : Type*} (I : Finset ι) (F : ι → FermionAmbientL2 n)
    {f : ι → Positions n → ℂ} (s : Spins n)
    (hf : ∀ i ∈ I, (F i s : Positions n → ℂ) =ᵐ[volume] f i) :
    (((∑ i ∈ I, F i) s) : Positions n → ℂ) =ᵐ[volume] fun x => ∑ i ∈ I, f i x := by
  classical
  revert hf
  induction I using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty, PiLp.zero_apply] using
      (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Positions n))))
  | insert i I hi ih =>
    intro hf
    rw [Finset.sum_insert hi]
    change (((F i s + (∑ j ∈ I, F j) s) : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add (F i s) ((∑ j ∈ I, F j) s), hf i (Finset.mem_insert_self i I),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))] with x h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, Finset.sum_insert hi]

/-- The physical finite linear combination of translated assignment products. -/
def assignmentGroundProductSum {ι : Type*} (σ : Fin n → Bool) (c : Bool → Spatial) (I : Finset ι)
    (z : ι → ℂ) (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)) :
    FermionAmbientL2 n :=
  ∑ i ∈ I, z i • assignmentGroundProduct σ c (u i) (v i)

theorem assignmentGroundProductSum_ae {ι : Type*} (σ : Fin n → Bool) (c : Bool → Spatial)
    (I : Finset ι) (z : ι → ℂ) (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)) (s : Spins n) :
    let S := electronicRegionIndices (some ∘ σ) false
    (assignmentGroundProductSum σ c I z u v s : Positions n → ℂ) =ᵐ[volume] fun x =>
      let p := electronicClusterFinSplit S (x - fun i => c (σ i))
      let t := electronicClusterSpinSplit S s
      ∑ i ∈ I, z i * ((u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2) := by
  apply ambient_sum_ae
  intro i _
  filter_upwards [Lp.coeFn_smul (z i) (assignmentGroundProduct σ c (u i) (v i) s),
    assignmentGroundProduct_ae σ c (u i) (v i) s] with x h₁ h₂
  change (z i • assignmentGroundProduct σ c (u i) (v i) s) x = _
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- The unscaled source associated with the actual physical linear
combination of translated fragment ground products exists in spinor L². -/
theorem exists_assignmentGroundProductSum_dipoleSource {ι : Type*}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (σ : Fin n → Bool) (c : Bool → Spatial) (e d₁ d₂ : Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (h₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (h₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ m₁.electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ m₂.electrons)
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Y₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Y₂ _ (v i)) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∃ w : FermionAmbientL2 n, ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] fun x =>
      electronicDipoleInteraction e d₁ d₂ (electronicClusterFinSplit S (x - fun i => c (σ i))) •
        assignmentGroundProductSum σ c I z u v s x := by
  let S := electronicRegionIndices (some ∘ σ) false
  obtain ⟨_, _, hW⟩ := exists_groundDipoleSource_scaledProductPhysicalCutoff_tail
    m₁ Y₁ m₂ Y₂ S h₁ h₂ hZ₁ hZ₂ (ι := ι)
  obtain ⟨w, hw, _, _⟩ := hW (fun i => c (σ i)) e d₁ d₂ I z u v hu hv
  refine ⟨w, fun s => ?_⟩
  filter_upwards [hw s, assignmentGroundProductSum_ae σ c I z u v s] with x hx hprod
  rw [hx, hprod]
  rfl

theorem farthestClusterDistance_le_centeredSplit (σ : Fin n → Bool)
    (c : Bool → Spatial) (hn : 0 < n) (x : Positions n) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p := electronicClusterFinSplit S (x - fun i => c (σ i))
    farthestClusterDistance c x hn ≤ ‖p.1‖ + ‖p.2‖ := by
  let S := electronicRegionIndices (some ∘ σ) false
  let y := x - fun i => c (σ i)
  let p := electronicClusterFinSplit S y
  change farthestClusterDistance c x hn ≤ ‖p.1‖ + ‖p.2‖
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hNear : nearestClusterDistance c (x i) ≤ dist (x i) (c (σ i)) :=
    Finset.inf'_le _ (Finset.mem_univ (σ i))
  apply hNear.trans
  rw [dist_eq_norm]
  change ‖y i‖ ≤ _
  by_cases hi : i ∈ S
  · have hh := norm_le_pi_norm p.1 (clusterInsideIndex S ⟨i, hi⟩)
    change ‖(electronicClusterFinSplit S y).1 (clusterInsideIndex S ⟨i, hi⟩)‖ ≤ _ at hh
    rw [electronicClusterFinSplit_left] at hh
    exact hh.trans (le_add_of_nonneg_right (norm_nonneg _))
  · have hh := norm_le_pi_norm p.2 (clusterOutsideIndex S ⟨i, hi⟩)
    change ‖(electronicClusterFinSplit S y).2 (clusterOutsideIndex S ⟨i, hi⟩)‖ ≤ _ at hh
    rw [electronicClusterFinSplit_right] at hh
    exact hh.trans (le_add_of_nonneg_left (norm_nonneg _))

theorem measurable_assignmentFarthest (c : Bool → Spatial) (hn : 0 < n) :
    Measurable (fun x : Positions n => farthestClusterDistance c x hn) := by
  apply Continuous.measurable
  unfold farthestClusterDistance nearestClusterDistance
  exact Continuous.finset_sup'_apply _ fun i _ => Continuous.finset_inf'_apply _ fun j _ =>
    (continuous_apply i).dist continuous_const

/-- The actual uncut finite ground-product state has a sixth spatial moment.
The proof uses the physical exponential estimates of the two isolated fragments. -/
theorem integrable_assignmentGroundProductSum_sixthMoment {ι : Type*}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (σ : Fin n → Bool) (c : Bool → Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hn : 0 < n) (h₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (h₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ m₁.electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ m₂.electrons)
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Y₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Y₂ _ (v i)) (s : Spins n) :
    Integrable (fun x => farthestClusterDistance c x hn ^ 6 *
      ‖assignmentGroundProductSum σ c I z u v s x‖ ^ 2) := by
  obtain ⟨a, ha, hA⟩ := exists_ground_exponentialValues_memLp m₁ Y₁ h₁ hZ₁
  obtain ⟨b, hb, hB⟩ := exists_ground_exponentialValues_memLp m₂ Y₂ h₂ hZ₂
  let S := electronicRegionIndices (some ∘ σ) false
  let X := Positions S.card × Positions (n - S.card)
  let t := electronicClusterSpinSplit S s
  let p (x : Positions n) : X := electronicClusterFinSplit S (x - fun j => c (σ j))
  let ρ (x : Positions n) := farthestClusterDistance c x hn
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have hP : MeasurePreserving p := by
    simpa only [p, Function.comp_apply, sub_eq_add_neg] using
      (measurePreserving_electronicClusterFinSplit S).comp
        (measurePreserving_add_right volume (fun j => -c (σ j) : Positions n))
  have hρM : Measurable ρ := measurable_assignmentFarthest c hn
  have hρ0 (x : Positions n) : 0 ≤ ρ x := farthestClusterDistance_nonneg c x hn
  have hpow (x : Positions n) :
      ρ x ^ 3 ≤ (6 / r ^ 3) * Real.exp (a * ‖(p x).1‖ + b * ‖(p x).2‖) := by
    have hle : r * ρ x ≤ a * ‖(p x).1‖ + b * ‖(p x).2‖ := by
      have h0 := mul_le_mul_of_nonneg_left (farthestClusterDistance_le_centeredSplit σ c hn x) hr.le
      change r * ρ x ≤ r * (‖(p x).1‖ + ‖(p x).2‖) at h0
      rw [mul_add] at h0
      exact h0.trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))
    have h := Real.pow_div_factorial_le_exp (r * ρ x) (mul_nonneg hr.le (hρ0 x)) 3
    have h' := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos 3 : 0 < (Nat.factorial 3 : ℝ))).mp h
    have h'' : r ^ 3 * ρ x ^ 3 ≤ 6 * Real.exp (r * ρ x) := by
      simpa only [mul_pow, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial], mul_comm] using h'
    calc
      _ ≤ 6 * Real.exp (r * ρ x) / r ^ 3 :=
        (le_div_iff₀ (pow_pos hr 3)).mpr (by simpa only [mul_comm] using h'')
      _ = (6 / r ^ 3) * Real.exp (r * ρ x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity)
  have hTerm (i : ι) (hi : i ∈ I) :
      MemLp (fun x => ρ x ^ 3 • assignmentGroundProduct σ c (u i) (v i) s x) 2 volume := by
    let f (x : Positions S.card) := Real.exp (a * ‖x‖) • (u i).val (t.1, none) x
    let g (y : Positions (n - S.card)) := Real.exp (b * ‖y‖) • (v i).val (t.2, none) y
    have hf : MemLp f 2 volume := hA (u i) (hu i hi) t.1
    have hg : MemLp g 2 volume := hB (v i) (hv i hi) t.2
    have hfM : StronglyMeasurable f :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((u i).val (t.1, none)))
    have hgM : StronglyMeasurable g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((v i).val (t.2, none)))
    have hFG : MemLp (fun p : X => f p.1 * g p.2) 2 volume := by
      rw [Measure.volume_eq_prod]
      have hmeas : StronglyMeasurable (fun p : X => f p.1 * g p.2) :=
        (hfM.comp_measurable measurable_fst).mul (hgM.comp_measurable measurable_snd)
      apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
      simpa only [norm_mul, mul_pow] using
        ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
          ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
    apply (hFG.comp_measurePreserving hP).of_le_mul (c := 6 / r ^ 3)
    · exact ((hρM.pow_const 3).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (assignmentGroundProduct σ c (u i) (v i) s)))
    · filter_upwards [assignmentGroundProduct_ae σ c (u i) (v i) s] with x hx
      change ‖ρ x ^ 3 • assignmentGroundProduct σ c (u i) (v i) s x‖ ≤
        (6 / r ^ 3) * ‖f (p x).1 * g (p x).2‖
      rw [hx, norm_smul, Real.norm_of_nonneg (pow_nonneg (hρ0 x) _), norm_mul]
      change ρ x ^ 3 * (‖(u i).val (t.1, none) (p x).1‖ * ‖(v i).val (t.2, none) (p x).2‖) ≤ _
      refine (mul_le_mul_of_nonneg_right (hpow x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
      simp only [f, g, norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_add]
      exact le_of_eq (by ring)
  let F (i : ι) (x : Positions n) := z i * (ρ x ^ 3 • assignmentGroundProduct σ c (u i) (v i) s x)
  have hF := memLp_finset_sum I (fun i hi => (hTerm i hi).const_mul (z i) :
    ∀ i ∈ I, MemLp (F i) 2 volume)
  have hEq : (fun x => ∑ i ∈ I, F i x) =ᵐ[volume]
      fun x => ρ x ^ 3 • assignmentGroundProductSum σ c I z u v s x := by
    have hs : ∀ i, (((z i • assignmentGroundProduct σ c (u i) (v i)) s) : Positions n → ℂ) =ᵐ[volume]
        fun x => z i * assignmentGroundProduct σ c (u i) (v i) s x := by
      intro i
      exact (Lp.coeFn_smul (z i) (assignmentGroundProduct σ c (u i) (v i) s)).mono fun x hx => hx
    filter_upwards [ambient_sum_ae I _ s (fun i _ => hs i)] with x hx
    change assignmentGroundProductSum σ c I z u v s x = _ at hx
    rw [hx]
    simp only [F, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hW := hF.ae_eq hEq
  apply ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW).congr
  apply Eventually.of_forall
  intro x
  change ‖ρ x ^ 3 • assignmentGroundProductSum σ c I z u v s x‖ ^ 2 =
    ρ x ^ 6 * ‖assignmentGroundProductSum σ c I z u v s x‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hρ0 x) _), mul_pow, ← pow_mul]

/-- For actual cutoff ground products the interacting cross source admits
the centered dipole replacement, including the physical sixth-moment error. -/
theorem exists_assignmentGroundProductSum_cutoff_cross_sub_dipole_le {ι : Type*}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r d : ℝ} (hR : 0 < R) (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R) (hd : 0 < d)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hsepD : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (h₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (h₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let S := electronicRegionIndices (some ∘ σ) false
    let U := assignmentGroundProductSum σ c I z u v
    let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * R)
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsepD (fun j => (hY j).trans hBR)
    ∃ w : FermionAmbientL2 n,
      (∀ s, (w s : Positions n → ℂ) =ᵐ[volume] fun x =>
        electronicDipoleInteraction e (fragmentNuclearDipoleAt m Y ν false (c false))
          (fragmentNuclearDipoleAt m Y ν true (c true))
          (electronicClusterFinSplit S (x - fun i => c (σ i))) • U s x) ∧
      ‖V (T U) - (((r ^ 3)⁻¹ : ℝ) : ℂ) • T w‖ ≤
        (128 * ((nuclearFragment m ν false).electrons : ℝ) *
          (nuclearFragment m ν true).electrons / r ^ 4) *
          Real.sqrt (assignmentPhysicalSixthMoment hn c B U) := by
  let S := electronicRegionIndices (some ∘ σ) false
  have hLeft : S.card ≤ (nuclearFragment m ν false).electrons :=
    ((electronicRegionIndices_some_comp_card σ false).trans
      ((congrArg (fun q' => q'.val false) hσ).trans (hneutral false))).le
  have hRight : n - S.card ≤ (nuclearFragment m ν true).electrons := by
    rw [← clusterComplementCard S, ← electronicRegionIndices_bool_true_eq_compl]
    exact ((electronicRegionIndices_some_comp_card σ true).trans
      ((congrArg (fun q' => q'.val true) hσ).trans (hneutral true))).le
  obtain ⟨w, hw⟩ := exists_assignmentGroundProductSum_dipoleSource
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ c e
    (fragmentNuclearDipoleAt m Y ν false (c false)) (fragmentNuclearDipoleAt m Y ν true (c true))
    I z u v h₁ h₂ hLeft hRight hu hv
  have hMoment := integrable_assignmentGroundProductSum_sixthMoment
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ c I z u v
    hn h₁ h₂ hLeft hRight hu hv
  exact ⟨w, hw, norm_ambientAssignmentCross_cutoff_sub_dipole_le m Y ν hn c q hneutral
    hR hr hNear hBR hd e he hsep hsepD hY σ hσ _ w hw hMoment⟩

end Isomerization
