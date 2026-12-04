import Isomerization.FiniteCutoffProjection
import Isomerization.TruncatedOccupationProductComplement

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [Fintype I] [Fintype J]

local notation "L2" => Lp ℂ 2 (μ.prod ν)

omit [SFinite μ] [SFinite ν] in
private theorem finiteDimensional_l2ProductTensorSpan (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) :
    FiniteDimensional ℂ (l2ProductTensorSpan a b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range (fun ij : I × J => l2ProductTensor (a ij.1) (b ij.2)))

/-- The physical orthogonal projection onto a finite tensor span. -/
def l2ProductTensorProjection (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) : L2 →L[ℂ] L2 := by
  letI := finiteDimensional_l2ProductTensorSpan a b
  letI : CompleteSpace (l2ProductTensorSpan a b) := FiniteDimensional.complete ℂ _
  exact (l2ProductTensorSpan a b).starProjection

omit [SFinite μ] [SFinite ν] in
theorem range_l2ProductTensorProjection (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) :
    LinearMap.range (l2ProductTensorProjection a b).toLinearMap = l2ProductTensorSpan a b := by
  letI := finiteDimensional_l2ProductTensorSpan a b
  letI : CompleteSpace (l2ProductTensorSpan a b) := FiniteDimensional.complete ℂ _
  exact (l2ProductTensorSpan a b).range_starProjection

omit [SFinite μ] [SFinite ν] in
theorem sub_l2ProductTensorProjection_mem_orthogonal (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) (x : L2) :
    x - l2ProductTensorProjection a b x ∈ (l2ProductTensorSpan a b)ᗮ := by
  letI := finiteDimensional_l2ProductTensorSpan a b
  letI : CompleteSpace (l2ProductTensorSpan a b) := FiniteDimensional.complete ℂ _
  exact (l2ProductTensorSpan a b).sub_starProjection_mem_orthogonal x

omit [SFinite μ] [SFinite ν] in
theorem l2ProductTensorProjection_inner (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν) (x y : L2) :
    inner ℂ (l2ProductTensorProjection a b x) y = inner ℂ x (l2ProductTensorProjection a b y) := by
  letI := finiteDimensional_l2ProductTensorSpan a b
  letI : CompleteSpace (l2ProductTensorSpan a b) := FiniteDimensional.complete ℂ _
  exact (l2ProductTensorSpan a b).inner_starProjection_left_eq_right x y

theorem l2ProductTensorProjection_apply_eq_groundProjection (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : L2) :
    l2ProductTensorProjection a b z = l2ProductGroundProjection a b z := by
  let tensor (ij : I × J) := l2ProductTensor (a ij.1) (b ij.2)
  letI := finiteDimensional_l2ProductTensorSpan a b
  letI : CompleteSpace (l2ProductTensorSpan a b) := FiniteDimensional.complete ℂ _
  have hRange : LinearMap.range (Fintype.linearCombination ℂ tensor) = l2ProductTensorSpan a b :=
    Fintype.range_linearCombination _ _
  change (l2ProductTensorSpan a b).starProjection z = _
  apply (l2ProductTensorSpan a b).eq_starProjection_of_mem_orthogonal
  · rw [← hRange]
    exact ⟨fun ij => inner ℂ (tensor ij) z, rfl⟩
  · rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← hRange] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [Fintype.linearCombination_apply, sum_inner]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [inner_smul_left]
    have h := l2ProductGroundProjection_sub_inner_eq_zero a b ha hb z ij.1 ij.2
    change inner ℂ (tensor ij) (z - l2ProductGroundProjection a b z) = 0 at h
    rw [h, mul_zero]

theorem l2ProductTensorProjection_sub_norm_sq_eq (a : I → Lp ℂ 2 μ) (b : J → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (z : L2) :
    ‖z - l2ProductTensorProjection a b z‖ ^ 2 =
      ‖z‖ ^ 2 - ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2 := by
  rw [l2ProductTensorProjection_apply_eq_groundProjection a b ha hb]
  exact l2ProductGroundProjection_sub_norm_sq_eq a b ha hb z

set_option maxHeartbeats 2500000 in
/-- Physical norm control of the two-fragment cutoff projection via the
relative errors of the individual fragment ground bases. -/
theorem norm_l2ProductTensorProjection_sub_le_of_cutoff (a a' : I → Lp ℂ 2 μ) (b b' : J → Lp ℂ 2 ν)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) {η ξ : ℝ} (hη : 0 ≤ η) (hξ : 0 ≤ ξ)
    (hA : ∀ i, ‖a i - a' i‖ ≤ η) (hB : ∀ j, ‖b j - b' j‖ ≤ ξ)
    (hSmall : (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (η + ξ + η * ξ) < 1) :
    let δ := (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (η + ξ + η * ξ)
    ‖l2ProductTensorProjection a b - l2ProductTensorProjection a' b'‖ ≤ δ + δ / (1 - δ) := by
  let P := l2ProductTensorSpan a b
  let Q := l2ProductTensorSpan a' b'
  letI : FiniteDimensional ℂ P := finiteDimensional_l2ProductTensorSpan a b
  letI : FiniteDimensional ℂ Q := finiteDimensional_l2ProductTensorSpan a' b'
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  letI : CompleteSpace Q := FiniteDimensional.complete ℂ Q
  let f (ij : I × J) := l2ProductTensor (a ij.1) (b ij.2)
  let f' (ij : I × J) := l2ProductTensor (a' ij.1) (b' ij.2)
  have hNear (ij : I × J) : ‖f ij - f' ij‖ ≤ η + ξ + η * ξ := by
    have h := norm_l2ProductTensor_sub_le_of_relative_errors (a ij.1) (a' ij.1) (b ij.2) (b' ij.2) hη
      (by simpa only [ha.norm_eq_one, mul_one] using hA ij.1)
      (by simpa only [hb.norm_eq_one, mul_one] using hB ij.2)
    simpa only [f, f', norm_l2ProductTensor, ha.norm_eq_one, hb.norm_eq_one, one_mul, mul_one] using h
  have hSmall' : (Fintype.card (I × J) : ℝ) * (η + ξ + η * ξ) < 1 := by
    simpa only [Fintype.card_prod, Nat.cast_mul] using hSmall
  have h := norm_starProjection_sub_le_of_near_orthonormal_family f f' (orthonormal_l2ProductTensor a b ha hb)
    P Q rfl rfl (by positivity : 0 ≤ η + ξ + η * ξ) hNear hSmall'
  dsimp only at h ⊢
  simpa only [Fintype.card_prod, Nat.cast_mul] using h

end Isomerization
