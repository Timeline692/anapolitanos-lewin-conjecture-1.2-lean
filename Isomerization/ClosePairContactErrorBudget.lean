import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true
namespace Isomerization

private theorem sqrt_div_pow_double {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    Real.sqrt (c / r ^ (2 * k)) = Real.sqrt c / r ^ k := by
  rw [pow_mul', Real.sqrt_div hc, Real.sqrt_sq (pow_nonneg hr.le _)]

/-- The exact near expectation has order at most inverse sixteenth; the
old correlated pair and spectator projection losses have square-root
scales inverse eighth and inverse forty-eighth. The contact Coulomb norm
has order inverse first. The sum is bounded by a fixed inverse-seventh
budget uniformly on all contact radii at least one. -/
theorem closePair_smoothContact_error_le_inverseSeventh
    {r A B C D I J : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hOld : I ≤ A / r ^ (16 : ℕ))
    (hNew : |J - I| ≤ (B / r) * (2 * Real.sqrt (C / r ^ (16 : ℕ)) +
      2 * Real.sqrt (D / r ^ (96 : ℕ)))) :
    J ≤ (A + 2 * B * (Real.sqrt C + Real.sqrt D)) * r⁻¹ ^ (7 : ℕ) := by
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hInv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hInvNonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hrPos.le
  have hPow (k : ℕ) (hk : 7 ≤ k) : r⁻¹ ^ k ≤ r⁻¹ ^ (7 : ℕ) :=
    pow_le_pow_of_le_one hInvNonneg hInv hk
  have h₁ := (abs_le.mp hNew).2
  have h₂ : A / r ^ (16 : ℕ) ≤ A * r⁻¹ ^ (7 : ℕ) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left (hPow 16 (by decide)) hA
  have hSqrtC : Real.sqrt (C / r ^ (16 : ℕ)) = Real.sqrt C / r ^ (8 : ℕ) :=
    sqrt_div_pow_double hrPos hC 8
  have hSqrtD : Real.sqrt (D / r ^ (96 : ℕ)) = Real.sqrt D / r ^ (48 : ℕ) :=
    sqrt_div_pow_double hrPos hD 48
  have h₃ : (B / r) * (2 * Real.sqrt (C / r ^ (16 : ℕ)) + 2 * Real.sqrt (D / r ^ (96 : ℕ))) ≤
      (2 * B * (Real.sqrt C + Real.sqrt D)) * r⁻¹ ^ (7 : ℕ) := by
    rw [hSqrtC, hSqrtD]
    simp only [div_eq_mul_inv, ← inv_pow]
    have hC' := mul_le_mul_of_nonneg_left (hPow 9 (by decide))
      (mul_nonneg (mul_nonneg zero_le_two hB) (Real.sqrt_nonneg C))
    have hD' := mul_le_mul_of_nonneg_left (hPow 49 (by decide))
      (mul_nonneg (mul_nonneg zero_le_two hB) (Real.sqrt_nonneg D))
    rw [show (B * r⁻¹) * (2 * (Real.sqrt C * r⁻¹ ^ (8 : ℕ)) + 2 * (Real.sqrt D * r⁻¹ ^ (48 : ℕ))) =
      (2 * B * Real.sqrt C) * r⁻¹ ^ (9 : ℕ) + (2 * B * Real.sqrt D) * r⁻¹ ^ (49 : ℕ) by ring]
    rw [show 2 * B * (Real.sqrt C + Real.sqrt D) * r⁻¹ ^ (7 : ℕ) =
      (2 * B * Real.sqrt C) * r⁻¹ ^ (7 : ℕ) + (2 * B * Real.sqrt D) * r⁻¹ ^ (7 : ℕ) by ring]
    exact add_le_add hC' hD'
  rw [add_mul]
  linarith only [hOld, h₁, h₂, h₃]

end Isomerization
