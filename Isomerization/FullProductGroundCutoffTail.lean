import Isomerization.AmbientProductBallCutoff
import Isomerization.FragmentRigidCutoff
import Isomerization.GroundCutoffRangeProjection
import Isomerization.BoundFragmentTransport

open MeasureTheory Filter Set
open scoped InnerProductSpace BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem scaledProductBallCutoff_mem_Icc (c : Positions n) (R : ℝ) (x : Positions n) :
    scaledProductBallCutoff c R x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using (scaledProductBallCutoff_norm_le_one c R x))⟩
  change 0 ≤ ∏ i : Fin n, ballPartition 1 0 false (((R / 16)⁻¹ • (x - c)) i)
  exact Finset.prod_nonneg fun i _ => ballPartition_nonneg 1 0 false _

private theorem ambientScaledProductBallCutoff_formError_le_massOn
    (c : Positions n) (A : Set (Positions n)) (hA : MeasurableSet A) (R : ℝ)
    (hone : ∀ x ∉ A, scaledProductBallCutoff c R x = 1) (u : sobolevGraphClosure n) :
    ‖ambientScaledProductBallCutoff c R (formEmbedding n u).val - (formEmbedding n u).val‖ ^ 2 ≤
      closedMassOn A u := by
  let z := (formEmbedding n u).val
  let M := ambientScaledProductBallCutoff c R
  change ‖M z - z‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2, closedMassOn]
  apply Finset.sum_le_sum
  intro s _
  change ‖M z s - z s‖ ^ 2 ≤ ∫ x in A, ‖z s x‖ ^ 2
  rw [spinorL2_norm_sq_eq_integral, ← integral_indicator hA]
  refine integral_mono_ae (spinorL2_integrable_norm_sq (M z s - z s))
    ((spinorL2_integrable_norm_sq (z s)).indicator hA) ?_
  filter_upwards [Lp.coeFn_sub (M z s) (z s), ambientScaledProductBallCutoff_ae c R z s]
    with x hSub hCut
  change ((M z s - z s : SpinorL2 n) x) = M z s x - z s x at hSub
  change M z s x = scaledProductBallCutoff c R x • z s x at hCut
  have hDiff : scaledProductBallCutoff c R x • z s x - z s x =
      (scaledProductBallCutoff c R x - 1) • z s x := by rw [sub_smul, one_smul]
  rw [hSub, hCut, hDiff]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h, norm_smul, mul_pow, Real.norm_eq_abs]
    have hRange := scaledProductBallCutoff_mem_Icc c R x
    rw [abs_of_nonpos (sub_nonpos.mpr hRange.2), neg_sub]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using (pow_le_pow_left₀ (sub_nonneg.mpr hRange.2) (sub_le_self 1 hRange.1) 2))
  · rw [indicator_of_notMem h, hone x h, sub_self, zero_smul, norm_zero]
    simp

/-- The same scaled cutoff used on the full molecule clips each actual
isolated basis state with a uniform tail bound under translation. -/
theorem exists_ambientScaledProductBallCutoff_singleGroundBasis_error
    (m : Molecule) (Z : Configuration m) (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c : Spatial) {R : ℝ}, 0 < R →
      ∀ (hb : FragmentBindingCondition m (translate m c Z) n)
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m (translate m c Z) n))),
        let v := (coulombGroundBasisVectorOfBinding m (translate m c Z) hb i).val
        ‖ambientScaledProductBallCutoff (fun _ => c) R v - v‖ ≤ M * Real.exp (-a * R) := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_singleClusterGround_exponential_tail_on_compact m hn hnZ
    (K := {Z}) isCompact_singleton (singleton_nonempty _)
  refine ⟨a / 16, Real.sqrt M, by positivity, Real.sqrt_nonneg _, fun c R hR hb i => ?_⟩
  let u := coulombGroundBasisFormOfBinding m (translate m c Z) hb i
  let v := (coulombGroundBasisVectorOfBinding m (translate m c Z) hb i).val
  let A := multiClusterExteriorRegion (n := n) (R / 16 / 2) (fun _ : Unit => c)
  have huv : (formEmbedding n u).val = v := congrArg Subtype.val
    (formEmbedding_coulombGroundBasisFormOfBinding m (translate m c Z) hb i)
  have hOne (x : Positions n) (hx : x ∉ A) : scaledProductBallCutoff (fun _ => c) R x = 1 := by
    apply scaledProductBallCutoff_one _ _ hR
    intro j
    by_contra! hj
    apply hx
    refine ⟨j, fun _ => ?_⟩
    linarith only [hj]
  have hLoss := ambientScaledProductBallCutoff_formError_le_massOn (fun _ => c) A
    (measurableSet_multiClusterExteriorRegion _ _) R hOne u
  rw [huv] at hLoss
  have hMass := hTail Z (mem_singleton _) c u
    (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m (translate m c Z) hb i) (R / 16)
  change ‖ambientScaledProductBallCutoff (fun _ => c) R v - v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))).mp
  have hExp : Real.exp (-(a / 16) * R) ^ 2 = Real.exp (-2 * a * (R / 16)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, Real.sq_sqrt hM, hExp, mul_comm M]
  exact hLoss.trans hMass

private theorem finrank_coulombGroundEigenspace_translate (m : Molecule) (Z : Configuration m) (c : Spatial) :
    Module.finrank ℂ (coulombHamiltonianGroundEigenspace m (translate m c Z) n) =
      Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Z n) := by
  let e := (translateFermionL2Equiv n c).toLinearEquiv
  let K := coulombHamiltonianGroundEigenspace m Z n
  have hm : K.map e.toLinearMap = coulombHamiltonianGroundEigenspace m (translate m c Z) n := by
    ext f
    obtain ⟨g, rfl⟩ := e.surjective f
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvg : v = g := e.injective heq
      exact (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z c g).mpr (hvg ▸ hv)
    · intro hg
      exact ⟨g, (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z c g).mp hg, rfl⟩
  rw [← hm]
  exact e.finrank_map_eq K

private theorem norm_sub_apply_le_on_orthonormal_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [Fintype ι] (e : ι → H) (he : Orthonormal ℂ e)
    (M : H →L[ℂ] H) {η : ℝ} (hNear : ∀ i, ‖M (e i) - e i‖ ≤ η)
    (p : Submodule.span ℂ (Set.range e)) :
    ‖M p.val - p.val‖ ≤ ((Fintype.card ι : ℝ) * η) * ‖p‖ := by
  let A := Fintype.linearCombination ℂ e
  have hRa : LinearMap.range A = Submodule.span ℂ (Set.range e) := Fintype.range_linearCombination _ _
  have hp : p.val ∈ LinearMap.range A := by rw [hRa]; exact p.property
  obtain ⟨q, hq⟩ := hp
  have hCoeff (i : ι) : ‖q i‖ ≤ ‖p‖ := by
    have hi : inner ℂ (e i) p.val = q i := by rw [← hq]; exact he.inner_right_fintype q i
    rw [← hi]
    simpa only [he.norm_eq_one i, one_mul] using norm_inner_le_norm (e i) p.val
  rw [← hq]
  change ‖M (∑ i, q i • e i) - (∑ i, q i • e i)‖ ≤ _
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp only [map_smul, ← smul_sub]
  calc
    _ ≤ ∑ i, ‖q i • (M (e i) - e i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖p‖ * η := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (hCoeff i) (hNear i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

private theorem orthonormal_spinorAmbientProduct {I J : Type*} (S : Finset (Fin n))
    {a : I → FermionAmbientL2 S.card} {b : J → FermionAmbientL2 (n - S.card)}
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    Orthonormal ℂ (fun ij : I × J => spinorAmbientProduct S (a ij.1) (b ij.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [spinorAmbientProduct_inner, (orthonormal_iff_ite.mp ha), (orthonormal_iff_ite.mp hb)]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

set_option maxHeartbeats 5000000 in
/-- The actual physical product-ball cutoff approximates the entire isolated
product ground span exponentially, uniformly in the two fragment translations. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_error
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card) (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ}, 0 < R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val - p.val‖ ≤
          (M * Real.exp (-a * R)) * ‖p‖ := by
  obtain ⟨a₁, M₁, ha₁, hM₁, hTail₁⟩ := exists_ambientScaledProductBallCutoff_singleGroundBasis_error m₁ Z₁ hn₁ hZ₁
  obtain ⟨a₂, M₂, ha₂, hM₂, hTail₂⟩ := exists_ambientScaledProductBallCutoff_singleGroundBasis_error m₂ Z₂ hn₂ hZ₂
  let a := min a₁ a₂
  let d₁ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Z₁ S.card)
  let d₂ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card))
  let M := (d₁ : ℝ) * d₂ * (M₁ + M₂ + M₁ * M₂)
  have ha : 0 < a := lt_min ha₁ ha₂
  refine ⟨a, M, ha, by positivity, fun c₁ c₂ R hR hb₁ hb₂ p => ?_⟩
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
  let u (i : I) := (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
  let v (j : J) := (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val
  let U := ambientScaledProductBallCutoff (fun _ : Fin S.card => c₁) R
  let V := ambientScaledProductBallCutoff (fun _ : Fin (n - S.card) => c₂) R
  let W := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R
  let f (ij : I × J) := spinorAmbientProduct S (u ij.1) (v ij.2)
  let t := Real.exp (-a * R)
  let η := (M₁ + M₂ + M₁ * M₂) * t
  have ht₀ : 0 ≤ t := Real.exp_nonneg _
  have ht : t ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_pos ha hR])
  have hOrtho₁ : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m₁ Y₁ hb₁)) i j
  have hOrtho₂ : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m₂ Y₂ hb₂)) i j
  have hNear (ij : I × J) : ‖W (f ij) - f ij‖ ≤ η := by
    let x := u ij.1
    let y := v ij.2
    let X := spinorAmbientL2ToL2 S.card
    let Y := spinorAmbientL2ToL2 (n - S.card)
    have hxnorm : ‖x‖ = 1 := hOrtho₁.norm_eq_one _
    have hynorm : ‖y‖ = 1 := hOrtho₂.norm_eq_one _
    have hx : ‖X x - X (U x)‖ ≤ (M₁ * t) * ‖X x‖ := by
      rw [← map_sub, X.norm_map, X.norm_map, hxnorm, mul_one, norm_sub_rev]
      exact (hTail₁ c₁ hR hb₁ ij.1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          nlinarith only [mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) hR.le])) hM₁)
    have hy : ‖Y y - Y (V y)‖ ≤ (M₂ * t) * ‖Y y‖ := by
      rw [← map_sub, Y.norm_map, Y.norm_map, hynorm, mul_one, norm_sub_rev]
      exact (hTail₂ c₂ hR hb₂ ij.2).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          nlinarith only [mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) hR.le])) hM₂)
    have hProd := norm_l2ProductTensor_sub_le_of_relative_errors (X x) (X (U x)) (Y y) (Y (V y))
      (mul_nonneg hM₁ (Real.exp_nonneg _)) hx hy
    have hSelf : ‖l2ProductTensor (X x) (Y y)‖ = 1 := by
      rw [norm_l2ProductTensor, X.norm_map, Y.norm_map, hxnorm, hynorm, one_mul]
    rw [hSelf, mul_one] at hProd
    change ‖W (spinorAmbientProduct S x y) - spinorAmbientProduct S x y‖ ≤ η
    rw [ambientScaledProductBallCutoff_spinorAmbientProduct,
      ← (spinorL2ClusterSplit S).norm_map, map_sub, spinorL2ClusterSplit_product, spinorL2ClusterSplit_product,
      norm_sub_rev]
    exact hProd.trans (by
      have hte : t ^ 2 ≤ t := by rw [pow_two]; exact mul_le_of_le_one_right ht₀ ht
      dsimp only [η]
      nlinarith only [mul_le_mul_of_nonneg_left hte (mul_nonneg hM₁ hM₂)])
  have h := norm_sub_apply_le_on_orthonormal_span f (orthonormal_spinorAmbientProduct S hOrtho₁ hOrtho₂)
    W hNear p
  have hDim : (Fintype.card (I × J) : ℝ) = (d₁ : ℝ) * d₂ := by
    dsimp only [I, J, d₁, d₂]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      finrank_coulombGroundEigenspace_translate, finrank_coulombGroundEigenspace_translate]
  rw [hDim] at h
  simpa only [M, η, t, mul_assoc] using h

set_option maxHeartbeats 4000000 in
/-- Exponential relative cutoff error and exponential approximation of the
exact physical cutoff-range projector, uniformly in both translations. -/
theorem exists_fullProductAmbientGroundProjection_scaledCutoff_error
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card) (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M R₀ : ℝ, 0 < a ∧ 0 ≤ M ∧ 0 < R₀ ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ}, R₀ ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card)),
        let K := fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂
        letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ _ m₂ _ S hb₁ hb₂
        let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R
        let δ := M * Real.exp (-a * R)
        δ ≤ 1 / 2 ∧ (∀ p : K, ‖T p.val - p.val‖ ≤ δ * ‖p‖) ∧
          ‖fullProductAmbientGroundProjection m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂ -
            cutoffRangeProjection K T‖ ≤ 3 * δ := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_error m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let R₀ := 1 + 2 * M / a
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨a, M, R₀, ha, hM, hR₀, fun c₁ c₂ R hRge hb₁ hb₂ => ?_⟩
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R
  let δ := M * Real.exp (-a * R)
  have hδ₀ : 0 ≤ δ := mul_nonneg hM (Real.exp_nonneg _)
  have hδ : δ ≤ 1 / 2 := by
    have hRa : 2 * M ≤ a * R := by
      have haux : 2 * M / a ≤ R := (le_add_of_nonneg_left zero_le_one).trans hRge
      simpa only [mul_comm a R] using (div_le_iff₀ ha).mp haux
    change M * Real.exp (-a * R) ≤ _
    rw [show -a * R = -(a * R) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.add_one_le_exp (a * R), hRa]
  have hδ₁ : δ < 1 := hδ.trans_lt (by norm_num)
  have hcut (p : K) : ‖T p.val - p.val‖ ≤ δ * ‖p‖ := hTail c₁ c₂ (hR₀.trans_le hRge) hb₁ hb₂ p
  refine ⟨hδ, hcut, ?_⟩
  change ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - cutoffRangeProjection K T‖ ≤ 3 * δ
  rw [fullProductAmbientGroundProjection_eq_starProjection]
  refine (norm_starProjection_sub_cutoffRangeProjection_le K T hδ₀ hδ₁ hcut).trans ?_
  have hd : δ / (1 - δ) ≤ 2 * δ := by
    apply (div_le_iff₀ (sub_pos.mpr hδ₁)).mpr
    nlinarith only [mul_nonneg hδ₀ (show 0 ≤ 1 - 2 * δ by linarith only [hδ])]
  linarith only [hd]

end Isomerization
