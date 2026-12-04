import Isomerization.FragmentTranslationGeometry

open Function
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1500000 in
/-- The exact fragment cutoff has a centre-independent spatial Hessian bound
of order `r⁻²`, including through both transition boundaries. -/
theorem exists_fragmentTranslationCutoff_spatialHessian_norm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ c z : Spatial,
      ‖fderiv ℝ (fderiv ℝ (fragmentTranslationCutoff r c)) z‖ ≤ C / r ^ 2 := by
  let base := ballPartition 1 (0 : Spatial) false
  have hBase : ContDiff ℝ ∞ base := ballPartition_smooth 1 0 false
  have hBaseD : ContDiff ℝ ∞ (fderiv ℝ base) := hBase.fderiv_right (by simp)
  have hSupport : HasCompactSupport base := ballPartition_inside_compact (by norm_num) 0
  obtain ⟨K, hK⟩ := ((hSupport.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (hBaseD.continuous_fderiv (by simp))
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨64 * K, by positivity, fun r hr c z => ?_⟩
  let a : ℝ := (r / 8)⁻¹
  let p (x : Spatial) := a • (x - c)
  let L : Spatial →L[ℝ] Spatial := a • ContinuousLinearMap.id ℝ Spatial
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have hp (x : Spatial) : HasFDerivAt p L x := ((hasFDerivAt_id x).sub_const c).const_smul a
  have hScale : fragmentTranslationCutoff r c = base ∘ p := by
    funext x
    simp only [fragmentTranslationCutoff, ballPartition, base, Function.comp_apply, p,
      inv_one, sub_zero, one_smul, a]
  have hFirst : fderiv ℝ (fragmentTranslationCutoff r c) = fun x => a • fderiv ℝ base (p x) := by
    funext x
    rw [hScale, (((hBase.differentiable (by simp) (p x)).hasFDerivAt).comp x (hp x)).fderiv]
    ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, L,
      ContinuousLinearMap.id_apply, map_smul]
  have hSecond : HasFDerivAt (fun x => a • fderiv ℝ base (p x))
      (a • (fderiv ℝ (fderiv ℝ base) (p z)).comp L) z :=
    (((hBaseD.differentiable (by simp) (p z)).hasFDerivAt.comp z (hp z)).const_smul a)
  have hL : ‖L‖ ≤ a := by
    change ‖a • ContinuousLinearMap.id ℝ Spatial‖ ≤ a
    calc
      _ ≤ ‖a‖ * ‖ContinuousLinearMap.id ℝ Spatial‖ := norm_smul_le _ _
      _ ≤ a := by
        rw [Real.norm_eq_abs, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le ContinuousLinearMap.norm_id_le
  have hA : a = 8 / r := inv_div r 8
  have hNum : a * (K * a) = 64 * K / r ^ 2 := by
    calc
      _ = K * (8 / r) ^ 2 := by rw [hA]; ring
      _ = _ := by rw [div_pow]; ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [hFirst, hSecond.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  let D := fderiv ℝ (fderiv ℝ base) (p z)
  have hLV := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  have hDL : ‖D (L v)‖ ≤ K * (a * ‖v‖) :=
    (D.le_opNorm (L v)).trans (mul_le_mul (hK (p z)) hLV (norm_nonneg _) hK₀)
  change ‖a • D (L v) w‖ ≤ (64 * K / r ^ 2 * ‖v‖) * ‖w‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  calc
    _ ≤ a * (‖D (L v)‖ * ‖w‖) := mul_le_mul_of_nonneg_left ((D (L v)).le_opNorm w) ha.le
    _ ≤ a * ((K * (a * ‖v‖)) * ‖w‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDL (norm_nonneg w)) ha.le
    _ = _ := by rw [← hNum]; ring

theorem fderiv_fderiv_fragmentTranslationMap_apply {ι : Type*} [Fintype ι]
    (r : ℝ) (c y : ι → Spatial) (z v : Spatial) :
    fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z v =
      ∑ a, (fderiv ℝ (fderiv ℝ (fragmentTranslationCutoff r (c a))) z v).smulRight (y a) := by
  let P (a : ι) := (ContinuousLinearMap.smulRightL ℝ Spatial Spatial).flip (y a)
  let D (a : ι) := fderiv ℝ (fderiv ℝ (fragmentTranslationCutoff r (c a))) z
  have hA (a : ι) : HasFDerivAt (fun x => P a (fderiv ℝ (fragmentTranslationCutoff r (c a)) x))
      ((P a).comp (D a)) z :=
    (P a).hasFDerivAt.comp z
      ((((ballPartition_smooth (r / 8) (c a) false).fderiv_right (m := ∞) (by simp)).differentiable
        (by simp) z).hasFDerivAt)
  have h := (hasFDerivAt_const (ContinuousLinearMap.id ℝ Spatial) z).add
    (HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ => hA a))
  have hEq : fderiv ℝ (fragmentTranslationMap r c y) =
      fun x => ContinuousLinearMap.id ℝ Spatial +
        ∑ a, P a (fderiv ℝ (fragmentTranslationCutoff r (c a)) x) :=
    funext (fderiv_fragmentTranslationMap r c y)
  change HasFDerivAt (fun x => ContinuousLinearMap.id ℝ Spatial +
    ∑ a, P a (fderiv ℝ (fragmentTranslationCutoff r (c a)) x)) (0 + ∑ a, (P a).comp (D a)) z at h
  rw [hEq, h.fderiv, zero_add, ContinuousLinearMap.sum_apply]
  rfl

/-- The spatial derivative of the translation differential is bounded by the
total translation length times the common inverse-square cutoff scale. -/
theorem exists_fragmentTranslationMap_spatialHessian_norm_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r > 0, ∀ (c y : ι → Spatial) (z : Spatial),
      ‖fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z‖ ≤ C / r ^ 2 * ∑ a, ‖y a‖ := by
  obtain ⟨C, hC, hCutoff⟩ := exists_fragmentTranslationCutoff_spatialHessian_norm_le
  refine ⟨C, hC, fun r hr c y z => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_fderiv_fragmentTranslationMap_apply]
  calc
    _ ≤ ∑ a, ‖(fderiv ℝ (fderiv ℝ (fragmentTranslationCutoff r (c a))) z v).smulRight (y a)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a, (C / r ^ 2 * ‖v‖) * ‖y a‖ := by
      apply Finset.sum_le_sum
      intro a _
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (hCutoff r hr (c a) z) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

end Isomerization
