import Isomerization.SpatialHessianMatrix
import Mathlib.Analysis.Calculus.MeanValue

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

private theorem fderiv_smul_of_homogeneous {H : Spatial → ℝ} (d : ℕ)
    (hDiff : Differentiable ℝ H)
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → H (t • x) = t ^ (d + 1) * H x)
    (x : Spatial) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ H (t • x) = t^d • fderiv ℝ H x := by
  have hLeft := (hDiff (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have hRight := (hDiff x).hasFDerivAt.const_mul (t ^ (d + 1))
  have hEq := (hLeft.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (hHom y t ht).symm)).unique hRight
  ext y
  have hEval := congrArg (fun L : Spatial →L[ℝ] ℝ => L y) hEq
  change fderiv ℝ H (t • x) (t • y) = (t ^ (d + 1)) * fderiv ℝ H x y at hEval
  rw [map_smul, smul_eq_mul, pow_succ', mul_assoc] at hEval
  exact mul_left_cancel₀ ht.ne' hEval

private theorem fderiv_add_axis_of_axis_deriv_zero {H : Spatial → ℝ} {z : Spatial}
    (hDiff : Differentiable ℝ H) (hAxis : ∀ u, fderiv ℝ H u z = 0) (u : Spatial) (s : ℝ) :
    fderiv ℝ H (u + s • z) = fderiv ℝ H u := by
  have hVal (u : Spatial) : H (u + s • z) = H u := by
    let g (t : ℝ) : ℝ := H (u + t • z)
    have hg (t : ℝ) : HasDerivAt g 0 t := by
      have hLine : HasDerivAt (fun t : ℝ => u + t • z) z t := by
        simpa only [one_smul] using (((hasDerivAt_id t).smul_const z).const_add u)
      simpa only [hAxis] using (hDiff (u + t • z)).hasFDerivAt.comp_hasDerivAt t hLine
    simpa only [g, zero_smul, add_zero] using
      is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) s 0
  have hLeft := (hDiff (u + s • z)).hasFDerivAt.comp u ((hasFDerivAt_id u).add_const (s • z))
  have hEq := (hLeft.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (hVal y).symm)).unique (hDiff u).hasFDerivAt
  ext y
  exact congrArg (fun L : Spatial →L[ℝ] ℝ => L y) hEq

/-- A leading homogeneous term constant along the radial axis and with first
differential bounded below on the tangent circle isolates a spherical
critical point when the derivative remainder has one higher order. -/
theorem sphere_first_differential_ne_zero_near_of_leading_jet {P H : Spatial → ℝ}
    {z : Spatial} (hz : ‖z‖ = 1) (d : ℕ) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hDiff : Differentiable ℝ H)
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → H (t • x) = t ^ (d + 1) * H x)
    (hAxis : ∀ u, fderiv ℝ H u z = 0)
    (hTangent : ∀ v : Spatial, ‖v‖ = 1 → ⟪z, v⟫_ℝ = 0 → c ≤ ‖fderiv ℝ H v‖)
    (hRemainder : ∀ u : Spatial, ‖u‖ ≤ 1 →
      ‖fderiv ℝ P (z + u) - fderiv ℝ H u‖ ≤ K * ‖u‖ ^ (d + 1)) :
    ∃ r > 0, ∀ y : Spatial, ‖y‖ = 1 → y ≠ z → ‖y - z‖ < r → fderiv ℝ P y ≠ 0 := by
  let C : ℝ := c / 2^d
  have hC : 0 < C := div_pos hc (by positivity)
  refine ⟨min 1 (C / (K + 1)), lt_min one_pos (div_pos hC (by linarith)), ?_⟩
  intro y hy hyz hyClose hyDiff
  let u := y - z
  have huPos : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  have huLtOne : ‖u‖ < 1 := (lt_min_iff.mp hyClose).1
  have huSmall : ‖u‖ < C / (K + 1) := (lt_min_iff.mp hyClose).2
  have hSecant : ⟪z, u⟫_ℝ = -‖u‖^2 / 2 := by
    have hSq := norm_sub_sq_real y z
    rw [hy, hz, real_inner_comm] at hSq
    simp only [u, inner_sub_right, real_inner_self_eq_norm_sq, hz, one_pow]
    linarith only [hSq]
  let w := u - ⟪z, u⟫_ℝ • z
  have hwOrth : ⟪z, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hz,
      one_pow, mul_one, sub_self]
  have hShift : ‖w - u‖ = ‖u‖^2 / 2 := by
    rw [show w - u = -(⟪z, u⟫_ℝ • z) from by dsimp only [w]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hz, mul_one, hSecant]
    have hNonneg : 0 ≤ ‖u‖^2 / 2 := by positivity
    rw [neg_div, abs_neg, abs_of_nonneg hNonneg]
  have hwBound : ‖u‖ / 2 ≤ ‖w‖ := by
    have hDist := norm_sub_norm_le u w
    rw [← norm_neg (u - w), neg_sub, hShift] at hDist
    nlinarith only [hDist, mul_nonneg huPos.le (sub_nonneg.mpr huLtOne.le)]
  have hwPos : 0 < ‖w‖ := (half_pos huPos).trans_le hwBound
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hwPos), inv_mul_cancel₀ hwPos.ne']
  have hvOrth : ⟪z, v⟫_ℝ = 0 := by simp only [v, real_inner_smul_right, hwOrth, mul_zero]
  have hRecover : ‖w‖ • v = w := by simp only [v, smul_inv_smul₀ hwPos.ne']
  have hAxis' : fderiv ℝ H w = fderiv ℝ H u := by
    rw [show w = u + (-⟪z, u⟫_ℝ) • z from by simp only [w, sub_eq_add_neg, neg_smul]]
    exact fderiv_add_axis_of_axis_deriv_zero hDiff hAxis u _
  have hLower : C * ‖u‖^d ≤ ‖fderiv ℝ H u‖ := calc
    C * ‖u‖^d = (‖u‖ / 2)^d * c := by simp only [C, div_pow]; ring
    _ ≤ ‖w‖^d * c := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (half_pos huPos).le hwBound _) hc.le
    _ ≤ ‖w‖^d * ‖fderiv ℝ H v‖ :=
      mul_le_mul_of_nonneg_left (hTangent v hv hvOrth) (pow_nonneg hwPos.le _)
    _ = ‖fderiv ℝ H (‖w‖ • v)‖ := by
      rw [fderiv_smul_of_homogeneous d hDiff hHom v hwPos,
        norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hwPos _)]
    _ = ‖fderiv ℝ H u‖ := by rw [hRecover, hAxis']
  have hUpper := hRemainder u huLtOne.le
  rw [show z + u = y from by dsimp only [u]; abel, hyDiff, zero_sub, norm_neg, pow_succ, mul_left_comm] at hUpper
  have hContradiction : C ≤ K * ‖u‖ := le_of_mul_le_mul_left (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hLower.trans hUpper) (pow_pos huPos _)
  have hProduct := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp huSmall
  nlinarith only [hProduct, hContradiction, huPos]

end Isomerization
