import Isomerization.DecoupledProductGap

open MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

section OrthonormalExpansion

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def orthonormalCoefficientExpansion (a : I → H) (z : H) : H :=
  ∑ i, inner ℂ (a i) z • a i

private theorem inner_orthonormalCoefficientExpansion (a : I → H) (ha : Orthonormal ℂ a)
    (z : H) (i : I) : inner ℂ (a i) (orthonormalCoefficientExpansion a z) = inner ℂ (a i) z :=
  ha.inner_right_fintype (fun j => inner ℂ (a j) z) i

private theorem norm_sq_sub_orthonormalCoefficientExpansion (a : I → H) (ha : Orthonormal ℂ a)
    (z : H) :
    ‖z - orthonormalCoefficientExpansion a z‖ ^ 2 = ‖z‖ ^ 2 - ∑ i, ‖inner ℂ (a i) z‖ ^ 2 := by
  let c (i : I) := inner ℂ (a i) z
  let p := orthonormalCoefficientExpansion a z
  have horth (i : I) : inner ℂ (a i) (z - p) = 0 := by
    rw [inner_sub_right, inner_orthonormalCoefficientExpansion a ha, sub_self]
  have hp : inner ℂ p (z - p) = 0 := by
    change inner ℂ (∑ i, c i • a i) (z - p) = 0
    simp only [sum_inner, inner_smul_left, horth, mul_zero, Finset.sum_const_zero]
  have hpNorm : ‖p‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    calc
      _ = (inner ℂ p p).re := (inner_self_eq_norm_sq (𝕜 := ℂ) p).symm
      _ = ∑ i, (conj (c i) * c i).re := by
        change (inner ℂ (∑ i, c i • a i) (∑ i, c i • a i)).re = _
        rw [ha.inner_sum c c Finset.univ, Complex.re_sum]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hPy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (z - p) hp
  rw [show p + (z - p) = z by abel, ← pow_two, ← pow_two, ← pow_two, hpNorm] at hPy
  linarith only [hPy]

end OrthonormalExpansion

variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [Fintype κ] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [Fintype ι] [Fintype κ] in
/-- Products of orthonormal fragment families are orthonormal in the
physical product space. -/
theorem orthonormal_l2ProductTensor (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    Orthonormal ℂ (fun i : ι × κ => l2ProductTensor (a i.1) (b i.2)) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [l2ProductTensor_inner, orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

/-- The orthogonal projection onto the finite reference ground products,
expressed by the coefficients of the physical vector. -/
def l2ProductGroundProjection (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (z : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 (μ.prod ν) :=
  orthonormalCoefficientExpansion (fun i : ι × κ => l2ProductTensor (a i.1) (b i.2)) z

omit [SFinite μ] [SFinite ν] in
private theorem l2ProductGroundProjection_eq_sum (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (z : Lp ℂ 2 (μ.prod ν)) :
    l2ProductGroundProjection a b z =
      ∑ i, ∑ j, inner ℂ (l2ProductTensor (a i) (b j)) z • l2ProductTensor (a i) (b j) := by
  rw [l2ProductGroundProjection, orthonormalCoefficientExpansion, Fintype.sum_prod_type]

theorem l2ProductGroundProjection_sub_inner_eq_zero (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) (i : ι) (j : κ) :
    inner ℂ (l2ProductTensor (a i) (b j)) (z - l2ProductGroundProjection a b z) = 0 := by
  rw [inner_sub_right]
  exact sub_eq_zero.mpr
    (inner_orthonormalCoefficientExpansion _ (orthonormal_l2ProductTensor a b ha hb) z (i, j)).symm

theorem l2ProductGroundProjection_sub_norm_sq_eq (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) :
    ‖z - l2ProductGroundProjection a b z‖ ^ 2 =
      ‖z‖ ^ 2 - ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2 := by
  unfold l2ProductGroundProjection
  rw [norm_sq_sub_orthonormalCoefficientExpansion _ (orthonormal_l2ProductTensor a b ha hb),
    Fintype.sum_prod_type]

private theorem left_adjoint_l2ProductTensor (a a' : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    adjoint (l2ProductTensorLeft a) (l2ProductTensor a' b) = (inner ℂ a a') • b := by
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, l2ProductTensorLeft_apply, l2ProductTensor_inner, inner_smul_right]

private theorem right_adjoint_l2ProductTensor (a : Lp ℂ 2 μ) (b b' : Lp ℂ 2 ν) :
    adjoint (l2ProductTensorRight b) (l2ProductTensor a b') = (inner ℂ b b') • a := by
  apply ext_inner_left ℂ
  intro v
  rw [adjoint_inner_right, l2ProductTensorRight_apply, l2ProductTensor_inner, inner_smul_right, mul_comm]

private theorem left_adjoint_l2ProductGroundProjection (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (z : Lp ℂ 2 (μ.prod ν)) (i : ι) :
    adjoint (l2ProductTensorLeft (a i)) (l2ProductGroundProjection a b z) =
      orthonormalCoefficientExpansion b (adjoint (l2ProductTensorLeft (a i)) z) := by
  classical
  rw [l2ProductGroundProjection_eq_sum, map_sum, orthonormalCoefficientExpansion]
  simp_rw [map_sum, map_smul, left_adjoint_l2ProductTensor,
    adjoint_inner_right, l2ProductTensorLeft_apply]
  rw [Finset.sum_eq_single i]
  · have hOne : inner ℂ (a i) (a i) = 1 := by simp [inner_self_eq_norm_sq_to_K, ha.norm_eq_one]
    simp only [hOne, one_smul]
  · intro k _ hki
    simp only [ha.inner_eq_zero hki.symm, zero_smul, smul_zero, Finset.sum_const_zero]
  · simp

private theorem right_adjoint_l2ProductGroundProjection (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) (j : κ) :
    adjoint (l2ProductTensorRight (b j)) (l2ProductGroundProjection a b z) =
      orthonormalCoefficientExpansion a (adjoint (l2ProductTensorRight (b j)) z) := by
  classical
  rw [l2ProductGroundProjection_eq_sum, Finset.sum_comm, map_sum, orthonormalCoefficientExpansion]
  simp_rw [map_sum, map_smul, right_adjoint_l2ProductTensor,
    adjoint_inner_right, l2ProductTensorRight_apply]
  rw [Finset.sum_eq_single j]
  · have hOne : inner ℂ (b j) (b j) = 1 := by simp [inner_self_eq_norm_sq_to_K, hb.norm_eq_one]
    simp only [hOne, one_smul]
  · intro k _ hkj
    simp only [hb.inner_eq_zero hkj.symm, zero_smul, smul_zero, Finset.sum_const_zero]
  · simp

/-- Removing the full ground-product projection leaves the left partial
projection defect unchanged. -/
theorem l2ProductGroundProjection_left_defect_eq (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) :
    let w := z - l2ProductGroundProjection a b z
    ‖w‖ ^ 2 - ∑ i, ‖adjoint (l2ProductTensorLeft (a i)) w‖ ^ 2 =
      ‖z‖ ^ 2 - ∑ i, ‖adjoint (l2ProductTensorLeft (a i)) z‖ ^ 2 := by
  dsimp only
  simp_rw [l2ProductGroundProjection_sub_norm_sq_eq a b ha hb, map_sub,
    left_adjoint_l2ProductGroundProjection a b ha, norm_sq_sub_orthonormalCoefficientExpansion b hb,
    adjoint_inner_right, l2ProductTensorLeft_apply]
  rw [Finset.sum_sub_distrib]
  ring

/-- Removing the full ground-product projection also leaves the right
partial projection defect unchanged. -/
theorem l2ProductGroundProjection_right_defect_eq (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) :
    let w := z - l2ProductGroundProjection a b z
    ‖w‖ ^ 2 - ∑ j, ‖adjoint (l2ProductTensorRight (b j)) w‖ ^ 2 =
      ‖z‖ ^ 2 - ∑ j, ‖adjoint (l2ProductTensorRight (b j)) z‖ ^ 2 := by
  dsimp only
  simp_rw [l2ProductGroundProjection_sub_norm_sq_eq a b ha hb, map_sub,
    right_adjoint_l2ProductGroundProjection a b hb, norm_sq_sub_orthonormalCoefficientExpansion a ha,
    adjoint_inner_right, l2ProductTensorRight_apply]
  rw [Finset.sum_sub_distrib]
  have hComm : (∑ j, ∑ i, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2) =
      ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2 := Finset.sum_comm
  rw [hComm]
  ring

/-- The sum of the two partial projection masses exceeds the total mass
by at most the full ground-product projection mass. -/
theorem l2Product_partialCoefficient_mass_sum_le_add_groundProjection
    (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : Lp ℂ 2 (μ.prod ν)) :
    (∑ i, ‖adjoint (l2ProductTensorLeft (a i)) z‖ ^ 2) +
        (∑ j, ‖adjoint (l2ProductTensorRight (b j)) z‖ ^ 2) ≤
      ‖z‖ ^ 2 + ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2 := by
  let w := z - l2ProductGroundProjection a b z
  have h₁ := l2ProductGroundProjection_left_defect_eq a b ha hb z
  have h₂ := l2ProductGroundProjection_right_defect_eq a b ha hb z
  have h₃ := l2ProductGroundProjection_sub_norm_sq_eq a b ha hb z
  have h₄ := l2Product_partialCoefficient_mass_sum_le a b ha hb w
    (l2ProductGroundProjection_sub_inner_eq_zero a b ha hb z)
  dsimp only at h₁ h₂
  dsimp only [w] at h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- The decoupled excess controls the full ground-product projection defect
for arbitrary physical vectors, without exact orthogonality. -/
theorem l2Product_excess_ge_min_gap_mul_groundProjection_defect
    (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν) (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (z : Lp ℂ 2 (μ.prod ν)) {g₁ g₂ E₁ E₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : g₁ * (‖z‖ ^ 2 - ∑ i, ‖adjoint (l2ProductTensorLeft (a i)) z‖ ^ 2) ≤ E₁)
    (h₂ : g₂ * (‖z‖ ^ 2 - ∑ j, ‖adjoint (l2ProductTensorRight (b j)) z‖ ^ 2) ≤ E₂) :
    min g₁ g₂ * (‖z‖ ^ 2 - ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2) ≤ E₁ + E₂ := by
  let w := z - l2ProductGroundProjection a b z
  have hLeft : g₁ * (‖w‖ ^ 2 - ∑ i, ‖adjoint (l2ProductTensorLeft (a i)) w‖ ^ 2) ≤ E₁ := by
    rw [l2ProductGroundProjection_left_defect_eq a b ha hb z]
    exact h₁
  have hRight : g₂ * (‖w‖ ^ 2 - ∑ j, ‖adjoint (l2ProductTensorRight (b j)) w‖ ^ 2) ≤ E₂ := by
    rw [l2ProductGroundProjection_right_defect_eq a b ha hb z]
    exact h₂
  have h := l2Product_excess_ge_min_gap_of_partialCoefficients a b ha hb w
    (l2ProductGroundProjection_sub_inner_eq_zero a b ha hb z) hg₁ hg₂ hLeft hRight
  rw [← l2ProductGroundProjection_sub_norm_sq_eq a b ha hb]
  exact h

end Isomerization
