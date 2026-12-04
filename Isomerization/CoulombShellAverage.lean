import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

noncomputable section

namespace Isomerization

/-- The exact polar-angle integral of the Coulomb kernel outside a shell.
Dividing by two gives the spherical mean (1/r). -/
theorem coulombShellAverage (r s : ℝ) (hs : 0 ≤ s) (hsr : s < r) :
    (∫ t in (-1 : ℝ)..1, (Real.sqrt (r ^ 2 + s ^ 2 + 2 * r * s * t))⁻¹) = 2 / r := by
  have hr : 0 < r := hs.trans_lt hsr
  by_cases hzero : s = 0
  · subst s
    norm_num [Real.sqrt_sq hr.le, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hzero)
  let A (t : ℝ) := r ^ 2 + s ^ 2 + 2 * r * s * t
  let g (t : ℝ) := (Real.sqrt (A t))⁻¹
  let F (t : ℝ) := Real.sqrt (A t) / (r * s)
  have hApos (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) : 0 < A t := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hmono : 0 ≤ (r * s) * (t + 1) :=
      mul_nonneg (mul_nonneg hr.le hs) (by linarith only [ht.1])
    dsimp only [A]
    nlinarith only [hmono, sq_pos_of_pos (sub_pos.mpr hsr)]
  have hAder (t : ℝ) : HasDerivAt A (2 * r * s) t := by
    have hi : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
    simpa only [A, mul_one] using (hi.const_mul (2 * r * s)).const_add (r ^ 2 + s ^ 2)
  have hD (t : ℝ) (ht : t ∈ uIcc (-1 : ℝ) 1) : HasDerivAt F (g t) t := by
    have h := ((Real.hasDerivAt_sqrt (hApos t ht).ne').comp t (hAder t)).div_const (r * s)
    refine h.congr_deriv ?_
    dsimp only [g]
    field_simp [hr.ne', hspos.ne', (Real.sqrt_pos.mpr (hApos t ht)).ne']
  have hAc : Continuous A := by
    dsimp [A]
    fun_prop
  have hInt : IntervalIntegrable g volume (-1) 1 :=
    ((Real.continuous_sqrt.comp hAc).continuousOn.inv₀
      (fun t ht => (Real.sqrt_pos.mpr (hApos t ht)).ne')).intervalIntegrable
  calc
    _ = F 1 - F (-1) := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt
    _ = _ := by
      have h₁ : A 1 = (r + s) ^ 2 := by dsimp [A]; ring
      have h₂ : A (-1) = (r - s) ^ 2 := by dsimp [A]; ring
      change Real.sqrt (A 1) / (r * s) - Real.sqrt (A (-1)) / (r * s) = _
      rw [h₁, h₂, Real.sqrt_sq (add_nonneg hr.le hs), Real.sqrt_sq (sub_nonneg.mpr hsr.le)]
      field_simp [hr.ne', hspos.ne']
      ring

private theorem shell_monomial_integrable (c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun t : ℝ => c * t ^ k) volume (-1) 1 :=
  (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _

theorem intervalIntegral_legendre_one : (∫ t in (-1 : ℝ)..1, t) = 0 := by
  norm_num [integral_id]

private theorem shell_integral_mul_id (c : ℝ) : (∫ t in (-1 : ℝ)..1, c * t) = 0 := by
  have h := intervalIntegral.integral_const_mul (a := (-1 : ℝ)) (b := 1)
    (μ := volume) c (fun x : ℝ => x)
  exact h.trans (by rw [intervalIntegral_legendre_one, mul_zero])

theorem intervalIntegral_legendre_two :
    (∫ t in (-1 : ℝ)..1, (3 * t ^ 2 - 1) / 2) = 0 := by
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_sub (shell_monomial_integrable 3 2) (intervalIntegrable_const (c := 1))]
  norm_num [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]

theorem intervalIntegral_legendre_three :
    (∫ t in (-1 : ℝ)..1, (5 * t ^ 3 - 3 * t) / 2) = 0 := by
  have h : IntervalIntegrable (fun t : ℝ => 3 * t) volume (-1) 1 := by
    simpa only [pow_one] using shell_monomial_integrable 3 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (shell_monomial_integrable 5 3) h,
    shell_integral_mul_id]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

theorem intervalIntegral_legendre_four :
    (∫ t in (-1 : ℝ)..1, (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8) = 0 := by
  have h₁ := shell_monomial_integrable 35 4
  have h₂ := shell_monomial_integrable 30 2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h₁.sub h₂)
    (intervalIntegrable_const (c := 3)), intervalIntegral.integral_sub h₁ h₂]
  norm_num [intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const, smul_eq_mul]

theorem intervalIntegral_legendre_five :
    (∫ t in (-1 : ℝ)..1, (63 * t ^ 5 - 70 * t ^ 3 + 15 * t) / 8) = 0 := by
  have h₁ := shell_monomial_integrable 63 5
  have h₂ := shell_monomial_integrable 70 3
  have h₃ : IntervalIntegrable (fun t : ℝ => 15 * t) volume (-1) 1 := by
    simpa only [pow_one] using shell_monomial_integrable 15 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h₁.sub h₂) h₃,
    intervalIntegral.integral_sub h₁ h₂, shell_integral_mul_id]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

end Isomerization
