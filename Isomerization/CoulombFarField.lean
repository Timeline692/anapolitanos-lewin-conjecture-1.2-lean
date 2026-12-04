import Isomerization.CoulombFarFieldPolynomial
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FunProp

open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

theorem continuous_coulombFarFieldTaylor (r : ℝ) (e : Spatial) :
    Continuous (coulombFarFieldTaylor r e) := by
  have hax : Continuous (fun w : Spatial => ⟪e, w⟫_ℝ) := continuous_const.inner continuous_id
  have hrad : Continuous (fun w : Spatial => ‖w‖ ^ 2) := continuous_norm.pow 2
  unfold coulombFarFieldTaylor
  apply continuous_finset_sum
  intro k _
  fin_cases k <;> simp [coulombMultipoleCoeff, coulombHomogeneousCoeff] <;> fun_prop

/-- An explicit uniform remainder after the terms through inverse order
six. The same estimate holds for every unit separation direction. -/
theorem abs_coulombFarFieldTaylor_remainder_le {r : ℝ} (hr : 0 < r) (e w : Spatial)
    (he : ‖e‖ = 1) (hw : 5 * ‖w‖ ≤ r) :
    |‖r • e + w‖⁻¹ - coulombFarFieldTaylor r e w| ≤ 1522 * ‖w‖ ^ 6 / r ^ 7 := by
  let ρ := ‖w‖ / r
  let x := ⟪e, w⟫_ℝ / r
  let y := ‖w‖ ^ 2 / r ^ 2
  let z := 2 * x + y
  let P := ∑ k : Fin 6, coulombHomogeneousCoeff x y k
  have hρ : 0 ≤ ρ := div_nonneg (norm_nonneg _) hr.le
  have hρ₅ : ρ ≤ 1 / 5 := by
    apply (div_le_iff₀ hr).mpr
    linarith only [hw]
  have hρ₁ : ρ ≤ 1 := hρ₅.trans (by norm_num)
  have hx : |x| ≤ ρ := by
    change |⟪e, w⟫_ℝ / r| ≤ ‖w‖ / r
    rw [abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (by simpa only [he, one_mul] using abs_real_inner_le_norm e w) hr.le
  have hy : |y| = ρ ^ 2 := by
    change |‖w‖ ^ 2 / r ^ 2| = (‖w‖ / r) ^ 2
    rw [abs_of_nonneg (by positivity), div_pow]
  have hz₁ : |z| ≤ 2 * ρ + ρ ^ 2 :=
    (abs_add_le (2 * x) y).trans (by
      rw [abs_mul, abs_of_nonneg zero_le_two, hy]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hx zero_le_two) _)
  have hz : |z| ≤ 1 / 2 := by
    have hρ₂ := pow_le_pow_left₀ hρ hρ₅ 2
    linarith only [hz₁, hρ₅, hρ₂]
  have hz' : |z| ≤ 3 * ρ := by
    have hρ₂ := mul_le_mul_of_nonneg_left hρ₁ hρ
    linarith only [hz₁, hρ₂, pow_two ρ]
  have h₁ : |(Real.sqrt (1 + z))⁻¹ - inverseSqrtTaylor5 z| ≤ 2 * (3 * ρ) ^ 6 :=
    (inverseSqrtTaylor5_error_le z hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz' _) zero_le_two)
  have h₂ : |inverseSqrtTaylor5 z - P| ≤ 64 * ρ ^ 6 :=
    abs_coulombTaylor_recombination_le hρ hρ₁ hx hy.le
  have hnorm : ‖r • e + w‖ = r * Real.sqrt (1 + z) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (Real.sqrt_nonneg _))).mp
    have hz0 : 0 ≤ 1 + z := by linarith only [(abs_le.mp hz).1]
    rw [mul_pow, Real.sq_sqrt hz0, norm_add_sq_real, norm_smul, he, mul_one,
      Real.norm_of_nonneg hr.le, real_inner_smul_left]
    dsimp only [z, x, y]
    field_simp
    ring
  have hP : r * coulombFarFieldTaylor r e w = P := mul_coulombFarFieldTaylor_eq r hr.ne' e w
  have hdiff : ‖r • e + w‖⁻¹ - coulombFarFieldTaylor r e w =
      r⁻¹ * ((Real.sqrt (1 + z))⁻¹ - P) := by
    have hscaled : r⁻¹ * P = coulombFarFieldTaylor r e w := by rw [← hP, inv_mul_cancel_left₀ hr.ne']
    rw [hnorm, mul_inv, mul_sub, hscaled]
  have ht : |(Real.sqrt (1+z))⁻¹ - P| ≤ 1522 * ρ ^ 6 := by
    calc
      _ ≤ |(Real.sqrt (1 + z))⁻¹ - inverseSqrtTaylor5 z| + |inverseSqrtTaylor5 z - P| :=
        abs_sub_le _ _ _
      _ ≤ 2 * (3 * ρ) ^ 6 + 64 * ρ ^ 6 := add_le_add h₁ h₂
      _ = _ := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr.le)]
  exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hr.le)).trans_eq (by
    dsimp only [ρ]
    rw [div_pow]
    field_simp)

theorem exists_coulombFarFieldTaylor_remainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ e w : Spatial, ‖e‖ = 1 → 5 * ‖w‖ ≤ r →
      |‖r • e + w‖⁻¹ - coulombFarFieldTaylor r e w| ≤ C * ‖w‖ ^ 6 / r ^ 7 :=
  ⟨1522, by norm_num, abs_coulombFarFieldTaylor_remainder_le⟩

end Isomerization
