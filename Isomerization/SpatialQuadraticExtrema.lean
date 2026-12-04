import Isomerization.ExteriorQuadraticHarmonic

open Set
open scoped Matrix

noncomputable section
namespace Isomerization

set_option maxHeartbeats 2500000 in
private theorem spatialQuadratic_coefficients_zero_of_nonnegative {a b c d e f : ℝ}
    (hTrace : a + b + c = 0) (hSign : ∀ x : Spatial, ‖x‖ = 1 → 0 ≤ spatialQuadratic a b c d e f x) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have hGlobal (x : Spatial) : 0 ≤ spatialQuadratic a b c d e f x := by
    by_cases hx : x = 0
    · rw [hx]
      simp [spatialQuadratic]
    · have hNorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hUnit : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hNorm]
      have h := hSign _ hUnit
      rw [spatialQuadratic_smul] at h
      exact nonneg_of_mul_nonneg_right h (sq_pos_of_ne_zero (inv_ne_zero hNorm))
  have hEval (p q r : ℝ) :
      0 ≤ a * p ^ 2 + b * q ^ 2 + c * r ^ 2 + 2 * d * p * q + 2 * e * p * r + 2 * f * q * r :=
    hGlobal (WithLp.toLp 2 ![p, q, r])
  have ha : 0 ≤ a := by simpa using hEval 1 0 0
  have hb : 0 ≤ b := by simpa using hEval 0 1 0
  have hc : 0 ≤ c := by simpa using hEval 0 0 1
  have ha' : a = 0 := by linarith
  have hb' : b = 0 := by linarith
  have hc' : c = 0 := by linarith
  have hd₁ := hEval 1 1 0
  have hd₂ := hEval 1 (-1) 0
  have he₁ := hEval 1 0 1
  have he₂ := hEval 1 0 (-1)
  have hf₁ := hEval 0 1 1
  have hf₂ := hEval 0 1 (-1)
  norm_num [ha', hb', hc'] at hd₁ hd₂ he₁ he₂ hf₁ hf₂
  exact ⟨ha', hb', hc', by linarith only [hd₁, hd₂], by linarith only [he₁, he₂],
    by linarith only [hf₁, hf₂]⟩

/-- A nonzero trace-free real quadratic form assumes both signs on the sphere. -/
theorem spatialQuadratic_exists_positive_negative_on_sphere {a b c d e f : ℝ}
    (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    (∃ x : Spatial, ‖x‖ = 1 ∧ 0 < spatialQuadratic a b c d e f x) ∧
      (∃ x : Spatial, ‖x‖ = 1 ∧ spatialQuadratic a b c d e f x < 0) := by
  have hNeg {a b c d e f : ℝ} (hTrace : a + b + c = 0)
      (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
      ∃ x : Spatial, ‖x‖ = 1 ∧ spatialQuadratic a b c d e f x < 0 := by
    by_contra! hSign
    exact hNonzero (spatialQuadratic_coefficients_zero_of_nonnegative hTrace hSign)
  have hn : ¬ (-a = 0 ∧ -b = 0 ∧ -c = 0 ∧ -d = 0 ∧ -e = 0 ∧ -f = 0) := by
    simpa only [neg_eq_zero] using hNonzero
  obtain ⟨x, hx, hNegative⟩ := hNeg (by linarith only [hTrace] : -a + -b + -c = 0) hn
  have hFlip : spatialQuadratic (-a) (-b) (-c) (-d) (-e) (-f) x =
      -spatialQuadratic a b c d e f x := by unfold spatialQuadratic; ring
  rw [hFlip] at hNegative
  exact ⟨⟨x, hx, neg_lt_zero.mp hNegative⟩, hNeg hTrace hNonzero⟩

/-- The exterior quadrupole has a positive global maximum and negative
global minimum on the sphere. -/
theorem exteriorQuadratic_exists_signed_sphericalExtrema {a b c d e f : ℝ}
    (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    let F := exteriorHomogeneousPotential 2 (spatialQuadratic a b c d e f)
    (∃ x : Spatial, ‖x‖ = 1 ∧ 0 < F x ∧ ∀ y, ‖y‖ = 1 → F y ≤ F x) ∧
      (∃ x : Spatial, ‖x‖ = 1 ∧ F x < 0 ∧ ∀ y, ‖y‖ = 1 → F x ≤ F y) := by
  intro F
  let P := spatialQuadratic a b c d e f
  let S := Metric.sphere (0 : Spatial) 1
  have hUnit (x : Spatial) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have hPotential (x : Spatial) (hx : ‖x‖ = 1) : F x = P x := by
    simp only [F, P, exteriorHomogeneousPotential, hx, one_zpow, one_mul]
  obtain ⟨⟨u, hu, hPos⟩, ⟨v, hv, hNeg⟩⟩ := spatialQuadratic_exists_positive_negative_on_sphere hTrace hNonzero
  have hS : IsCompact S := isCompact_sphere _ _
  have hNE : S.Nonempty := ⟨u, (hUnit u).mpr hu⟩
  have hCont : ContinuousOn P S := (contDiff_spatialQuadratic a b c d e f).continuous.continuousOn
  obtain ⟨x, hx, hMax⟩ := hS.exists_isMaxOn hNE hCont
  obtain ⟨y, hy, hMin⟩ := hS.exists_isMinOn hNE hCont
  have hx' := (hUnit x).mp hx
  have hy' := (hUnit y).mp hy
  constructor
  · refine ⟨x, hx', ?_, fun z hz => ?_⟩
    · rw [hPotential x hx']
      exact hPos.trans_le (hMax ((hUnit u).mpr hu))
    · rw [hPotential z hz, hPotential x hx']
      exact hMax ((hUnit z).mpr hz)
  · refine ⟨y, hy', ?_, fun z hz => ?_⟩
    · rw [hPotential y hy']
      exact (hMin ((hUnit v).mpr hv)).trans_lt hNeg
    · rw [hPotential z hz, hPotential y hy']
      exact hMin ((hUnit z).mpr hz)

end Isomerization
