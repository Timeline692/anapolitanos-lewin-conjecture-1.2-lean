import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

namespace Isomerization

/-- The Taylor polynomial of `(1 + z)⁻¹ᐟ²` through degree five. -/
def inverseSqrtTaylor5 (z : ℝ) : ℝ :=
  1 - z / 2 + 3 * z ^ 2 / 8 - 5 * z ^ 3 / 16 + 35 * z ^ 4 / 128 - 63 * z ^ 5 / 256

private def inverseSqrtTaylor5SquaredResidual (z : ℝ) : ℝ :=
  (29568 - 12672 * z + 8316 * z ^ 2 - 6160 * z ^ 3 + 4851 * z ^ 4 - 3969 * z ^ 5) / 65536

private theorem inverseSqrtTaylor5_squared_residual (z : ℝ) :
    1 - (1 + z) * inverseSqrtTaylor5 z ^ 2 = z ^ 6 * inverseSqrtTaylor5SquaredResidual z := by
  unfold inverseSqrtTaylor5 inverseSqrtTaylor5SquaredResidual
  ring

private theorem abs_inverseSqrtTaylor5SquaredResidual_le_one {z : ℝ} (hz : |z| ≤ 1) :
    |inverseSqrtTaylor5SquaredResidual z| ≤ 1 := by
  have hp (k : ℕ) : -(1 : ℝ) ≤ z ^ k ∧ z ^ k ≤ 1 := by
    apply abs_le.mp
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hz
  unfold inverseSqrtTaylor5SquaredResidual
  rw [abs_le]
  constructor
  · linarith only [(hp 1).2, (hp 2).1, (hp 3).2, (hp 4).1, (hp 5).2]
  · linarith only [(hp 1).1, (hp 2).2, (hp 3).1, (hp 4).2, (hp 5).1]

theorem abs_inverseSqrtTaylor5_squared_residual_le (z : ℝ) (hz : |z| ≤ 1) :
    |1 - (1 + z) * inverseSqrtTaylor5 z ^ 2| ≤ |z| ^ 6 := by
  rw [inverseSqrtTaylor5_squared_residual, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) (abs_inverseSqrtTaylor5SquaredResidual_le_one hz)

private theorem inverseSqrtTaylor5_nonneg {z : ℝ} (hz : |z| ≤ 1 / 2) :
    0 ≤ inverseSqrtTaylor5 z := by
  have hp (k : ℕ) : z ^ k ≤ (1 / 2 : ℝ) ^ k := calc
    _ ≤ |z ^ k| := le_abs_self _
    _ = |z| ^ k := abs_pow _ _
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hz _
  unfold inverseSqrtTaylor5
  nlinarith only [hp 1, hp 3, hp 5, sq_nonneg z, sq_nonneg (z ^ 2)]

/-- Uniform sixth-order remainder on the half-unit interval. -/
theorem inverseSqrtTaylor5_error_le (z : ℝ) (hz : |z| ≤ 1 / 2) :
    |(Real.sqrt (1 + z))⁻¹ - inverseSqrtTaylor5 z| ≤ 2 * |z| ^ 6 := by
  let t := Real.sqrt (1 + z)
  let p := inverseSqrtTaylor5 z
  have hzlow : -(1 / 2 : ℝ) ≤ z := (abs_le.mp hz).1
  have ht : (1 / 2 : ℝ) ≤ t := Real.le_sqrt_of_sq_le (by linarith only [hzlow])
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht
  have hp : 0 ≤ p := inverseSqrtTaylor5_nonneg hz
  have ht2 : t ^ 2 = 1 + z := Real.sq_sqrt (by linarith only [hzlow])
  have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
  have hfac : t * (1 + t * p) * (t⁻¹ - p) = 1 - (1 + z) * p ^ 2 := by
    rw [← ht2]
    calc
      _ = (t * t⁻¹) * (1 + t * p) - t * p - t ^ 2 * p ^ 2 := by ring
      _ = _ := by rw [htinv]; ring
  have hD : (1 / 2 : ℝ) ≤ t * (1 + t * p) :=
    ht.trans (le_mul_of_one_le_right htpos.le (le_add_of_nonneg_right (mul_nonneg htpos.le hp)))
  have hhalf : (1 / 2 : ℝ) * |t⁻¹ - p| ≤ |1 - (1 + z) * p ^ 2| := calc
    _ ≤ (t * (1 + t * p)) * |t⁻¹ - p| := mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    _ = _ := by
      rw [← hfac, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hD)]
  have hres := abs_inverseSqrtTaylor5_squared_residual_le z (hz.trans (by norm_num))
  change |t⁻¹ - p| ≤ 2 * |z| ^ 6
  linarith only [hhalf, hres]

end Isomerization
