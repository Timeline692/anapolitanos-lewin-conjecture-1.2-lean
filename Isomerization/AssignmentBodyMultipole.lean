import Isomerization.AssignmentGroundLowCross
import Mathlib.LinearAlgebra.Vandermonde

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- Charge positions of one fragment measured relative to its own centre. -/
def bodyFrameChargePosition (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool)
    (Z : Configuration (nuclearFragment m ν a)) {k : ℕ} (x : Positions k) :
    FragmentChargeIndex m ν a k → Spatial
  | .inl j => Z.val j
  | .inr j => x j

/-- The Coulomb kernel in the two fixed fragment frames. -/
def bodyFrameCrossKernelSum (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    {a b : ℕ} (K : Spatial → ℝ) (p : Positions a × Positions b) : ℝ :=
  signedChargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    (bodyFrameChargePosition m ν false Z₁ p.1) (bodyFrameChargePosition m ν true Z₂ p.2) K

/-- Spin amplitudes of the fixed product ground family in body coordinates. -/
def bodyFrameProductSumValue {ι : Type*} [Fintype ι] (S : Finset (Fin n))
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (s : Spins n) (p : Positions S.card × Positions (n - S.card)) : ℂ :=
  let t := electronicClusterSpinSplit S s
  ∑ i, z i * ((u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2)

private theorem fragmentChargePosition_sub_center (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (a : Bool) (Z : Configuration (nuclearFragment m ν a))
    (c : Spatial) (hY : nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) c Z)
    {k : ℕ} (x : Positions k) (j : FragmentChargeIndex m ν a k) :
    fragmentChargePosition m Y ν a x j - c = bodyFrameChargePosition m ν a Z (x - fun _ => c) j := by
  cases j with
  | inl j => simp [fragmentChargePosition, bodyFrameChargePosition, hY, translate]
  | inr j => rfl

theorem clusterCrossKernelSum_eq_bodyFrameCrossKernelSum (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (c : Bool → Spatial)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    {a b : ℕ} (K : Spatial → ℝ) (p : Positions a × Positions b) :
    clusterCrossKernelSum m Y ν (c false) (c true) K p.1 p.2 =
      bodyFrameCrossKernelSum m ν Z₁ Z₂ K (p.1 - fun _ => c false, p.2 - fun _ => c true) := by
  simp only [clusterCrossKernelSum, bodyFrameCrossKernelSum]
  rw [show (fun j => fragmentChargePosition m Y ν false p.1 j - c false) =
    bodyFrameChargePosition m ν false Z₁ (p.1 - fun _ => c false) from
      funext (fragmentChargePosition_sub_center m Y ν false Z₁ (c false) hY₁ p.1)]
  rw [show (fun j => fragmentChargePosition m Y ν true p.2 j - c true) =
    bodyFrameChargePosition m ν true Z₂ (p.2 - fun _ => c true) from
      funext (fragmentChargePosition_sub_center m Y ν true Z₂ (c true) hY₂ p.2)]

/-- Split coordinates and remove both assigned centre shifts from a product spinor. -/
theorem assignmentGroundProductSum_split_bodyFrame_ae {ι : Type*} [Fintype ι]
    (σ : Fin n → Bool) (c : Bool → Spatial) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (z : ι → ℂ) (s : Spins n),
      (fun p : Positions S.card × Positions (n - S.card) =>
        assignmentGroundProductSum σ c Finset.univ z u v s ((electronicClusterFinSplit S).symm p)) =ᵐ[volume]
        fun p => bodyFrameProductSumValue S u v z s
          (p.1 - fun _ => c false, p.2 - fun _ => c true) := by
  dsimp only
  intro u v z s
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  have h := (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving.ae
    (assignmentGroundProductSum_ae σ c Finset.univ z u v s)
  filter_upwards [h] with p hp
  change assignmentGroundProductSum σ c Finset.univ z u v s (E.symm p) =
    bodyFrameProductSumValue S u v z s (E (E.symm p - fun i => c (σ i))) at hp
  rwa [electronicClusterFinSplit_sub_assignment_centers, MeasurableEquiv.apply_symm_apply] at hp

set_option maxHeartbeats 1500000 in
/-- An exact change of variables puts every uncut mixed kernel entry in the
fixed product ground family. The identity applies to each Taylor coefficient. -/
theorem assignmentGround_kernelMatrix_eq_bodyFrame {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial) (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (σ : Fin n → Bool) (K : Spatial → ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E := electronicClusterFinSplit S
    let X := Positions S.card × Positions (n - S.card)
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (z z' : ι → ℂ) (s : Spins n),
      let U := assignmentGroundProductSum σ c Finset.univ z u v
      let U' := assignmentGroundProductSum σ c Finset.univ z' u v
      let f (p : X) := (clusterCrossKernelSum m Y ν (c false) (c true) K p.1 p.2 : ℂ) *
        conj (U s (E.symm p)) * U' s (E.symm p)
      let g (p : X) := (bodyFrameCrossKernelSum m ν Z₁ Z₂ K p : ℂ) *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
      (Integrable f ↔ Integrable g) ∧ (∫ p, f p) = ∫ p, g p := by
  dsimp only
  intro u v z z' s
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  let X := Positions S.card × Positions (n - S.card)
  let d := ((fun _ : Fin S.card => -c false), (fun _ : Fin (n - S.card) => -c true))
  let D : X ≃ᵐ X := MeasurableEquiv.addRight d
  have hD : MeasurePreserving D volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume d.1).prod (measurePreserving_add_right volume d.2)
  let U (q : ι → ℂ) := assignmentGroundProductSum σ c Finset.univ q u v
  let f (p : X) := (clusterCrossKernelSum m Y ν (c false) (c true) K p.1 p.2 : ℂ) *
    conj (U z s (E.symm p)) * U z' s (E.symm p)
  let g (p : X) := (bodyFrameCrossKernelSum m ν Z₁ Z₂ K p : ℂ) *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have hU (q : ι → ℂ) :
      (fun p : X => U q s (E.symm p)) =ᵐ[volume] fun p => bodyFrameProductSumValue S u v q s (D p) := by
    change (fun p : X => U q s (E.symm p)) =ᵐ[volume]
      fun p => bodyFrameProductSumValue S u v q s (p.1 + d.1, p.2 + d.2)
    simpa only [sub_eq_add_neg, Pi.neg_def] using assignmentGroundProductSum_split_bodyFrame_ae σ c u v q s
  have hs : f =ᵐ[volume] fun p => g (D p) := by
    filter_upwards [hU z, hU z'] with p hp hp'
    change U z s (E.symm p) = _ at hp
    change U z' s (E.symm p) = _ at hp'
    simp only [f, g, hp, hp', clusterCrossKernelSum_eq_bodyFrameCrossKernelSum m Y ν Z₁ Z₂ c hY₁ hY₂]
    all_goals rfl
  refine ⟨?_, (integral_congr_ae hs).trans (hD.integral_comp D.measurableEmbedding g)⟩
  have hi : Integrable (fun p => g (D p)) ↔ Integrable g :=
    hD.integrable_comp_emb D.measurableEmbedding (g := g)
  exact (integrable_congr hs).trans hi

/-- A fixed-reference coefficient of the Taylor matrix between two product
ground superpositions. There are no translation or separation parameters. -/
def bodyFrameMultipoleMatrixCoefficient {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (k : Fin 6) : ℂ :=
  ∑ s : Spins n, ∫ p : Positions S.card × Positions (n - S.card),
    (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
      conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p

private theorem bodyFrameCrossKernelSum_coulombFarFieldTaylor (m : Molecule)
    (ν : Fin m.nuclei → Bool) (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (e : Spatial) (r : ℝ)
    {a b : ℕ} (p : Positions a × Positions b) :
    bodyFrameCrossKernelSum m ν Z₁ Z₂ (coulombFarFieldTaylor r e) p =
      ∑ k : Fin 6, bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p /
        r ^ (k.val + 1) := by
  simp only [bodyFrameCrossKernelSum, signedChargeCrossSum, coulombFarFieldTaylor,
    Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  trans ∑ i : FragmentChargeIndex m ν false a, ∑ k : Fin 6,
    ∑ j : FragmentChargeIndex m ν true b,
      fragmentPointCharge m ν false i * fragmentPointCharge m ν true j *
        (coulombMultipoleCoeff e
          (bodyFrameChargePosition m ν true Z₂ p.2 j - bodyFrameChargePosition m ν false Z₁ p.1 i) k /
          r ^ (k.val + 1))
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_comm

set_option maxHeartbeats 1800000 in
/-- The spin-summed uncut physical Taylor matrix is a finite sum of fixed
body-frame matrices with just the explicit inverse separation powers. -/
theorem assignmentGround_uncutTaylor_eq_bodyFrameMultipoleMatrix {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial) (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (σ : Fin n → Bool) (e : Spatial) (r : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E := electronicClusterFinSplit S
    let X := Positions S.card × Positions (n - S.card)
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)) (z z' : ι → ℂ),
      (∀ (s : Spins n) (k : Fin 6), Integrable (fun p : X =>
        (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
          conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p)) →
      let U := assignmentGroundProductSum σ c Finset.univ z u v
      let U' := assignmentGroundProductSum σ c Finset.univ z' u v
      (∑ s : Spins n, ∫ p : X,
        (clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2 : ℂ) *
          conj (U s (E.symm p)) * U' s (E.symm p)) =
      ∑ k : Fin 6, (r : ℂ)⁻¹ ^ (k.val + 1) *
        bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z z' e k := by
  dsimp only
  intro u v z z' h
  let S := electronicRegionIndices (some ∘ σ) false
  let X := Positions S.card × Positions (n - S.card)
  let G (s : Spins n) (k : Fin 6) (p : X) :=
    (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
      conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have hG (s : Spins n) (k : Fin 6) : Integrable (fun p => (r : ℂ)⁻¹ ^ (k.val + 1) * G s k p) :=
    (h s k).const_mul _
  have hsum (s : Spins n) (p : X) :
      (bodyFrameCrossKernelSum m ν Z₁ Z₂ (coulombFarFieldTaylor r e) p : ℂ) *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p =
        ∑ k : Fin 6, (r : ℂ)⁻¹ ^ (k.val + 1) * G s k p := by
    rw [bodyFrameCrossKernelSum_coulombFarFieldTaylor, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G, div_eq_mul_inv, inv_pow]
    push_cast
    ring
  calc
    _ = ∑ s : Spins n, ∫ p : X, ∑ k : Fin 6, (r : ℂ)⁻¹ ^ (k.val + 1) * G s k p := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(assignmentGround_kernelMatrix_eq_bodyFrame m Y ν Z₁ Z₂ c hY₁ hY₂ σ (coulombFarFieldTaylor r e)
        u v z z' s).2]
      exact integral_congr_ae (ae_of_all _ (hsum s))
    _ = _ := by
      simp only [integral_finset_sum _ (fun k _ => hG _ k), integral_const_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      rfl

private theorem integrable_of_multipole_samples {X : Type*} [MeasureSpace X]
    (F : Fin 6 → X → ℂ)
    (h : ∀ j : Fin 6, Integrable (fun x => ∑ k : Fin 6, ((j.val : ℂ) + 1)⁻¹ ^ (k.val + 1) * F k x)) :
    ∀ k, Integrable (F k) := by
  let q (j : Fin 6) := ((j.val : ℂ) + 1)⁻¹
  let A := Matrix.diagonal q * Matrix.vandermonde q
  have hA (j k : Fin 6) : A j k = q j ^ (k.val + 1) := by
    simp only [A, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ', q]
  have hq' : Function.Injective q := by
    intro i j hij
    have hij' := congrArg (fun z : ℂ => z⁻¹) hij
    simp only [q, inv_inv, add_left_inj] at hij'
    exact Fin.ext (Nat.cast_injective hij')
  have hq (j : Fin 6) : q j ≠ 0 := by
    change ((j.val : ℂ) + 1)⁻¹ ≠ 0
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.val))
  have hAdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hq i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hq')
  let G (j : Fin 6) (x : X) := (A *ᵥ (fun k => F k x)) j
  have hG (j : Fin 6) : Integrable (G j) := by
    simp only [G, Matrix.mulVec, dotProduct, hA]
    exact h j
  intro k
  have hBack (x : X) : ∑ j : Fin 6, A⁻¹ k j * G j x = F k x := by
    change (A⁻¹ *ᵥ (A *ᵥ (fun j => F j x))) k = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  exact (integrable_finset_sum Finset.univ fun j _ => (hG j).const_mul (A⁻¹ k j)).congr
    (ae_of_all _ hBack)

set_option maxHeartbeats 2000000 in
/-- For actual product ground coefficients, each fixed-body multipole
integrand is integrable. This follows by interpolating the sixth-order
Taylor polynomial at six positive inverse separations using the common
exponential moments of the isolated ground states. -/
theorem integrable_bodyFrameMultipoleMatrixCoefficient_ground {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial) (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (σ : Fin n → Bool) (e : Spatial) (he : ‖e‖ ≤ 1) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card ≤ (nuclearFragment m ν false).electrons → n - S.card ≤ (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) →
      ∀ (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
      ∀ (s : Spins n) (k : Fin 6),
        Integrable (fun p : Positions S.card × Positions (n - S.card) =>
          (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
            conj (bodyFrameProductSumValue S u v (fun i => z i) s p) *
            bodyFrameProductSumValue S u v (fun i => z' i) s p) := by
  dsimp only
  intro u v h₁ h₂ hZ₁ hZ₂ hu hv z z' hz hz' s
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  let X := Positions S.card × Positions (n - S.card)
  let U (q : PiLp 2 (fun _ : ι => ℂ)) := assignmentGroundProductSum σ c Finset.univ (fun i => q i) u v
  let f (q : PiLp 2 (fun _ : ι => ℂ)) (p : X) := U q s (E.symm p)
  let F (k : Fin 6) (p : X) :=
    (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
      conj (bodyFrameProductSumValue S u v (fun i => z i) s p) *
      bodyFrameProductSumValue S u v (fun i => z' i) s p
  obtain ⟨τ, _, hτ, _, hExp⟩ :=
    exists_assignmentGroundProductSum_splitExponentialMoment m₁ Z₁ m₂ Z₂ σ S rfl u v h₁ h₂ hZ₁ hZ₂ hu hv
  have hf (q : PiLp 2 (fun _ : ι => ℂ)) : AEStronglyMeasurable (f q) :=
    (Lp.aestronglyMeasurable (U q s)).comp_quasiMeasurePreserving
      (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving
  apply integrable_of_multipole_samples F
  intro j
  let r : ℝ := j.val + 1
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
  have hP : Measurable P := measurable_clusterCrossKernelSum m Y ν _ _ _
    (continuous_coulombFarFieldTaylor r e).measurable
  have hY := dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂
  have hB := (sourceScale_pos m ν Z₁ Z₂).le
  have hMom (q : PiLp 2 (fun _ : ι => ℂ)) (hq : ‖q‖ ≤ 1) :=
    (clusterCrossTaylor_splitMoment_of_exponentialMoment m Y ν S c hB hτ hr hY e he
      (U q) (hExp c q hq).1).1 s
  have hi := (scaledBallCutoff_matrix_sub_le_of_exponentialMoment P hP (c false) (c true)
    (R := 1) (σ := τ / 2) zero_lt_one (by positivity) (f z) (f z') (hf z) (hf z')
    (hMom z hz) (hMom z' hz')).1
  have hi' := (assignmentGround_kernelMatrix_eq_bodyFrame m Y ν Z₁ Z₂ c hY₁ hY₂ σ
    (coulombFarFieldTaylor r e) u v (fun i => z i) (fun i => z' i) s).1.mp hi
  refine hi'.congr (ae_of_all _ fun p => ?_)
  change (bodyFrameCrossKernelSum m ν Z₁ Z₂ (coulombFarFieldTaylor r e) p : ℂ) *
      conj (bodyFrameProductSumValue S u v (fun i => z i) s p) *
      bodyFrameProductSumValue S u v (fun i => z' i) s p = _
  rw [bodyFrameCrossKernelSum_coulombFarFieldTaylor, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [F, r, div_eq_mul_inv, inv_pow]
  push_cast
  ring

/-- In neutral configurations the first two fixed matrices vanish before
integration. -/
theorem bodyFrameMultipoleMatrixCoefficient_neutral_zero_one {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial)
    (h₁ : S.card = (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card = (nuclearFragment m ν true).electrons) :
    bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z z' e 0 = 0 ∧
      bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z z' e 1 = 0 := by
  let q := fragmentPointCharge m ν false (n := S.card)
  let q' := fragmentPointCharge m ν true (n := n - S.card)
  have hq : (∑ i, q i) = 0 := by
    dsimp only [q]
    rw [fragmentPointCharge_sum, h₁, sub_self]
  have hq' : (∑ i, q' i) = 0 := by
    dsimp only [q']
    rw [fragmentPointCharge_sum, h₂, sub_self]
  have hlead (p : Positions S.card × Positions (n - S.card)) :=
    neutral_chargeCrossSum_leading q q' (bodyFrameChargePosition m ν false Z₁ p.1)
      (bodyFrameChargePosition m ν true Z₂ p.2) e hq hq'
  have h0 (p : Positions S.card × Positions (n - S.card)) :
      bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w 0) p = 0 := by
    simp only [bodyFrameCrossKernelSum, signedChargeCrossSum, coulombMultipoleCoeff_zero]
    exact (hlead p).1
  have h1 (p : Positions S.card × Positions (n - S.card)) :
      bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w 1) p = 0 := by
    simp only [bodyFrameCrossKernelSum, signedChargeCrossSum, coulombMultipoleCoeff_one]
    exact (hlead p).2.1
  simp [bodyFrameMultipoleMatrixCoefficient, h0, h1]

/-- Actual neutral ground states give the uncut mixed Taylor matrix in the
fixed fragment family with no independent integrability assumptions. -/
theorem assignmentGround_uncutTaylor_eq_bodyFrameMultipoleMatrix_neutral {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial) (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (σ : Fin n → Bool) (e : Spatial) (he : ‖e‖ ≤ 1) (r : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E := electronicClusterFinSplit S
    let X := Positions S.card × Positions (n - S.card)
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card = (nuclearFragment m ν false).electrons → n - S.card = (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) →
      ∀ (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
      let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
      let U' := assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v
      (∑ s : Spins n, ∫ p : X,
        (clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2 : ℂ) *
          conj (U s (E.symm p)) * U' s (E.symm p)) =
      ∑ k : Fin 4, (r : ℂ)⁻¹ ^ (k.val + 3) *
        bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z' i) e
          k.succ.succ := by
  dsimp only
  intro u v h₁ h₂ hZ₁ hZ₂ hu hv z z' hz hz'
  let S := electronicRegionIndices (some ∘ σ) false
  let C := bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z' i) e
  have hi := integrable_bodyFrameMultipoleMatrixCoefficient_ground m Y ν Z₁ Z₂ c hY₁ hY₂ σ e he
    u v h₁ h₂ hZ₁.le hZ₂.le hu hv z z' hz hz'
  rw [assignmentGround_uncutTaylor_eq_bodyFrameMultipoleMatrix m Y ν Z₁ Z₂ c hY₁ hY₂ σ e r
    u v (fun i => z i) (fun i => z' i) hi]
  obtain ⟨h0, h1⟩ :=
    bodyFrameMultipoleMatrixCoefficient_neutral_zero_one m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z' i) e hZ₁ hZ₂
  change (∑ k : Fin 6, (r : ℂ)⁻¹ ^ (k.val + 1) * C k) =
    ∑ k : Fin 4, (r : ℂ)⁻¹ ^ (k.val + 3) * C k.succ.succ
  change C 0 = 0 at h0
  change C 1 = 0 at h1
  rw [Fin.sum_univ_succ]
  simp only [h0, mul_zero, zero_add]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, h1, mul_zero, zero_add]
  all_goals rfl

end Isomerization
