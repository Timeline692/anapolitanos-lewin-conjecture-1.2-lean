import Isomerization.InverseSqrtTaylor
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

open Filter Topology

noncomputable section

namespace Isomerization

/-- The first derivative of `inverseSqrtTaylor5`. -/
def inverseSqrtTaylor5Deriv (z : ℝ) : ℝ :=
  -1 / 2 + 3 * z / 4 - 15 * z ^ 2 / 16 + 35 * z ^ 3 / 32 - 315 * z ^ 4 / 256

/-- The second derivative of `inverseSqrtTaylor5`. -/
def inverseSqrtTaylor5SecondDeriv (z : ℝ) : ℝ :=
  3 / 4 - 15 * z / 8 + 105 * z ^ 2 / 32 - 315 * z ^ 3 / 64

private theorem hasDerivAt_scaled_power (c d : ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => c * t ^ n / d) (c * (↑n * z ^ (n - 1)) / d) z :=
  (HasDerivAt.const_mul c (hasDerivAt_pow n z)).div_const d

theorem inverseSqrtTaylor5_hasDerivAt (z : ℝ) :
    HasDerivAt inverseSqrtTaylor5 (inverseSqrtTaylor5Deriv z) z := by
  have h₁ := HasDerivAt.sub (hasDerivAt_const z (1 : ℝ)) (HasDerivAt.div_const (hasDerivAt_id z) 2)
  have h₂ := HasDerivAt.add h₁ (hasDerivAt_scaled_power 3 8 2 z)
  have h₃ := HasDerivAt.sub h₂ (hasDerivAt_scaled_power 5 16 3 z)
  have h₄ := HasDerivAt.add h₃ (hasDerivAt_scaled_power 35 128 4 z)
  have h := HasDerivAt.sub h₄ (hasDerivAt_scaled_power 63 256 5 z)
  refine h.congr_deriv ?_
  unfold inverseSqrtTaylor5Deriv
  norm_num
  ring

theorem inverseSqrtTaylor5_deriv (z : ℝ) :
    deriv inverseSqrtTaylor5 z = inverseSqrtTaylor5Deriv z :=
  (inverseSqrtTaylor5_hasDerivAt z).deriv

theorem inverseSqrtTaylor5_hasDerivAt_deriv (z : ℝ) :
    HasDerivAt (deriv inverseSqrtTaylor5) (inverseSqrtTaylor5SecondDeriv z) z := by
  rw [show deriv inverseSqrtTaylor5 = inverseSqrtTaylor5Deriv from
    funext inverseSqrtTaylor5_deriv]
  have h₁ := HasDerivAt.add (hasDerivAt_const z (-1 / 2 : ℝ))
    (HasDerivAt.div_const (HasDerivAt.const_mul 3 (hasDerivAt_id z)) 4)
  have h₂ := HasDerivAt.sub h₁ (hasDerivAt_scaled_power 15 16 2 z)
  have h₃ := HasDerivAt.add h₂ (hasDerivAt_scaled_power 35 32 3 z)
  have h := HasDerivAt.sub h₃ (hasDerivAt_scaled_power 315 256 4 z)
  refine h.congr_deriv ?_
  unfold inverseSqrtTaylor5SecondDeriv
  norm_num
  ring

theorem inverseSqrtTaylor5_second_deriv (z : ℝ) :
    deriv (deriv inverseSqrtTaylor5) z = inverseSqrtTaylor5SecondDeriv z :=
  (inverseSqrtTaylor5_hasDerivAt_deriv z).deriv

theorem inverseSqrt_hasDerivAt (z : ℝ) (hz : 0 < 1 + z) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t))⁻¹)
      (-(Real.sqrt (1 + z))⁻¹ / (2 * (1 + z))) z := by
  have hs : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + z))) z := by
    simpa only [mul_one] using
      (Real.hasDerivAt_sqrt hz.ne').comp z ((hasDerivAt_id z).const_add 1)
  have h := hs.inv (Real.sqrt_pos.mpr hz).ne'
  refine h.congr_deriv ?_
  simp only [Real.sq_sqrt hz.le]
  field_simp [(Real.sqrt_pos.mpr hz).ne', hz.ne']

theorem inverseSqrt_hasDerivAt_deriv (z : ℝ) (hz : 0 < 1 + z) :
    HasDerivAt (deriv (fun t : ℝ => (Real.sqrt (1 + t))⁻¹))
      (-3 * deriv (fun t : ℝ => (Real.sqrt (1 + t))⁻¹) z / (2 * (1 + z))) z := by
  let f (t : ℝ) := (Real.sqrt (1 + t))⁻¹
  have hlocal : deriv f =ᶠ[𝓝 z] fun t => -f t / (2 * (1 + t)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hz]
      with t ht
    exact (inverseSqrt_hasDerivAt t ht).deriv
  have hden : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 z := by
    simpa only [mul_one] using HasDerivAt.const_mul (2 : ℝ) ((hasDerivAt_id z).const_add 1)
  have hden' : 2 * (1 + z) ≠ 0 := mul_ne_zero (by norm_num) hz.ne'
  have h := ((HasDerivAt.neg (inverseSqrt_hasDerivAt z hz)).div hden hden').congr_of_eventuallyEq hlocal
  refine h.congr_deriv ?_
  rw [(inverseSqrt_hasDerivAt z hz).deriv]
  simp only [Pi.neg_apply]
  field_simp [hz.ne', (Real.sqrt_pos.mpr hz).ne']
  norm_num

private theorem inverseSqrtTaylor5_deriv_residual (z : ℝ) :
    (1 + z) * deriv inverseSqrtTaylor5 z + inverseSqrtTaylor5 z / 2 =
      -(693 / 512) * z ^ 5 := by
  rw [inverseSqrtTaylor5_deriv]
  unfold inverseSqrtTaylor5 inverseSqrtTaylor5Deriv
  ring

private theorem inverseSqrtTaylor5_second_deriv_residual (z : ℝ) :
    (1 + z) * deriv (deriv inverseSqrtTaylor5) z + 3 * deriv inverseSqrtTaylor5 z / 2 =
      -(3465 / 512) * z ^ 4 := by
  rw [inverseSqrtTaylor5_second_deriv, inverseSqrtTaylor5_deriv]
  unfold inverseSqrtTaylor5SecondDeriv inverseSqrtTaylor5Deriv
  ring

/-- Uniform fifth-order remainder for the derivative of the inverse square root. -/
theorem inverseSqrtTaylor5_deriv_error_le (z : ℝ) (hz : |z| ≤ 1 / 2) :
    |deriv (fun t : ℝ => (Real.sqrt (1 + t))⁻¹) z - deriv inverseSqrtTaylor5 z| ≤
      4 * |z| ^ 5 := by
  let f (t : ℝ) := (Real.sqrt (1 + t))⁻¹
  let e := f z - inverseSqrtTaylor5 z
  let e' := deriv f z - deriv inverseSqrtTaylor5 z
  have hzlo : (1 / 2 : ℝ) ≤ 1 + z := by linarith only [(abs_le.mp hz).1]
  have hzpos : 0 < 1 + z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hzlo
  have hf : (1 + z) * deriv f z = -f z / 2 := by
    dsimp only [f]
    rw [(inverseSqrt_hasDerivAt z hzpos).deriv]
    field_simp [hzpos.ne']
  have hres := inverseSqrtTaylor5_deriv_residual z
  have he : (1 + z) * e' = -(e / 2) + (693 / 512) * z ^ 5 := by
    dsimp only [e, e']
    rw [mul_sub, hf]
    linarith only [hres]
  have habs : (1 + z) * |e'| ≤ |e| / 2 + (693 / 512) * |z| ^ 5 := calc
    _ = |(1 + z) * e'| := by rw [abs_mul, abs_of_pos hzpos]
    _ ≤ |-(e / 2)| + |(693 / 512 : ℝ) * z ^ 5| := by rw [he]; exact abs_add_le _ _
    _ = _ := by rw [abs_neg, abs_div, abs_mul, abs_pow]; norm_num
  have hpow : |z| ^ 6 ≤ (1 / 2) * |z| ^ 5 := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hz (pow_nonneg (abs_nonneg _) _)
  have heabs : |e| ≤ 2 * |z| ^ 6 := inverseSqrtTaylor5_error_le z hz
  have hlow := mul_le_mul_of_nonneg_right hzlo (abs_nonneg e')
  change |e'| ≤ _
  linarith only [habs, hpow, heabs, hlow, pow_nonneg (abs_nonneg z) 5]

/-- Uniform fourth-order remainder for the second derivative of the inverse square root. -/
theorem inverseSqrtTaylor5_second_deriv_error_le (z : ℝ) (hz : |z| ≤ 1 / 2) :
    |deriv (deriv (fun t : ℝ => (Real.sqrt (1 + t))⁻¹)) z -
      deriv (deriv inverseSqrtTaylor5) z| ≤ 20 * |z| ^ 4 := by
  let f (t : ℝ) := (Real.sqrt (1 + t))⁻¹
  let e' := deriv f z - deriv inverseSqrtTaylor5 z
  let e'' := deriv (deriv f) z - deriv (deriv inverseSqrtTaylor5) z
  have hzlo : (1 / 2 : ℝ) ≤ 1 + z := by linarith only [(abs_le.mp hz).1]
  have hzpos : 0 < 1 + z := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hzlo
  have hf : (1 + z) * deriv (deriv f) z = -3 * deriv f z / 2 := by
    dsimp only [f]
    rw [(inverseSqrt_hasDerivAt_deriv z hzpos).deriv]
    field_simp [hzpos.ne']
  have hres := inverseSqrtTaylor5_second_deriv_residual z
  have he : (1 + z) * e'' = -(3 * e' / 2) + (3465 / 512) * z ^ 4 := by
    dsimp only [e', e'']
    rw [mul_sub, hf]
    linarith only [hres]
  have habs : (1 + z) * |e''| ≤ 3 * |e'| / 2 + (3465 / 512) * |z| ^ 4 := calc
    _ = |(1 + z) * e''| := by rw [abs_mul, abs_of_pos hzpos]
    _ ≤ |-(3 * e' / 2)| + |(3465 / 512 : ℝ) * z ^ 4| := by rw [he]; exact abs_add_le _ _
    _ = _ := by rw [abs_neg, abs_div, abs_mul, abs_mul, abs_pow]; norm_num
  have hpow : |z| ^ 5 ≤ (1 / 2) * |z| ^ 4 := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hz (pow_nonneg (abs_nonneg _) _)
  have heabs : |e'| ≤ 4 * |z| ^ 5 := inverseSqrtTaylor5_deriv_error_le z hz
  have hlow := mul_le_mul_of_nonneg_right hzlo (abs_nonneg e'')
  change |e''| ≤ _
  linarith only [habs, hpow, heabs, hlow, pow_nonneg (abs_nonneg z) 4]

end Isomerization
