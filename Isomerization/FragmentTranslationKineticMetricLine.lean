import Isomerization.FragmentTranslationMetricVariation
import Mathlib.Analysis.Calculus.Deriv.Shift

open scoped ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- At every point on a displacement line where the total displacement is
small, the actual kinetic metric is smooth with uniform value, slope and
curvature bounds. One constant works for all centres, directions, times
and spatial points. -/
theorem exists_fragmentTranslationKineticMetric_displacement_line_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (z : Spatial) (t : ℝ),
      (∑ a, ‖(y + t • h) a‖) ≤ r / (2 * C) →
      let M := fun s : ℝ => fragmentTranslationKineticMetric r c (y + s • h) z
      ContDiffAt ℝ ∞ M t ∧ ‖M t‖ ≤ 4 ∧
        ‖deriv M t‖ ≤ 16 * (C / r * ∑ a, ‖h a‖) ∧
        ‖deriv (deriv M) t‖ ≤ 96 * (C / r * ∑ a, ‖h a‖) ^ 2 := by
  obtain ⟨C₁, hC₁, hVariation⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  obtain ⟨C₂, hC₂, hDeriv⟩ := exists_fragmentTranslationKineticMetric_parameter_deriv_bounds (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y h z t ht => ?_⟩
  let v := y + t • h
  let M (s : ℝ) := fragmentTranslationKineticMetric r c (y + s • h) z
  let N (s : ℝ) := fragmentTranslationKineticMetric r c (v + s • h) z
  change ContDiffAt ℝ ∞ M t ∧ ‖M t‖ ≤ 4 ∧
    ‖deriv M t‖ ≤ 16 * (C / r * ∑ a, ‖h a‖) ∧
    ‖deriv (deriv M) t‖ ≤ 96 * (C / r * ∑ a, ‖h a‖) ^ 2
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖v a‖) ≤ r / (2 * D) :=
    ht.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hHalf : ‖fderiv ℝ (fragmentTranslationMap r c v) z - (1 : Spatial →L[ℝ] Spatial)‖ ≤ 1 / 2 := by
    rw [← fragmentTranslationDifferentialVariation_apply]
    refine (hVariation r hr c v z).trans ((mul_le_mul_of_nonneg_left
      (hSmall C₁ hC₁ (le_max_left _ _)) (by positivity)).trans_eq ?_)
    field_simp
  have hTranslate : N = fun s => M (s + t) := by
    funext s
    change fragmentTranslationKineticMetric r c ((y + t • h) + s • h) z =
      fragmentTranslationKineticMetric r c (y + (s + t) • h) z
    rw [add_smul, add_assoc, add_comm (s • h) (t • h)]
  have hFirstTranslate : deriv N = fun s => deriv M (s + t) := by
    rw [hTranslate]
    exact funext (deriv_comp_add_const M t)
  have hSecondTranslate : deriv (deriv N) 0 = deriv (deriv M) t := by
    rw [hFirstTranslate, deriv_comp_add_const, zero_add]
  obtain ⟨hFirst, hSecond⟩ := hDeriv r hr c v h z (hSmall C₂ hC₂ (le_max_right _ _))
  change ‖deriv N 0‖ ≤ _ at hFirst
  change ‖deriv (deriv N) 0‖ ≤ _ at hSecond
  simp only [hFirstTranslate, zero_add] at hFirst
  rw [hSecondTranslate] at hSecond
  have hMono : C₂ / r * (∑ a, ‖h a‖) ≤ C / r * (∑ a, ‖h a‖) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hr.le)
      (Finset.sum_nonneg fun a _ => norm_nonneg (h a))
  exact ⟨contDiffAt_fragmentTranslationKineticMetric_displacement_line r c y h z t
      (isUnit_of_half_close_to_one hHalf), norm_fragmentTranslationKineticMetric_le_four r c v z hHalf,
    hFirst.trans (mul_le_mul_of_nonneg_left hMono (by norm_num)),
    hSecond.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMono 2) (by norm_num))⟩

end Isomerization
