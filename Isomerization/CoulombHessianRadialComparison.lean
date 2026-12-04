import Isomerization.RadialCoulombForceDifferences

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

private theorem radialCoulombForceFirst_as_fraction (v : Spatial) {x : Spatial} (hx : x ≠ 0) :
    radialCoulombForceFirst v x =
      (3 * ⟪v, x⟫_ℝ ^ 2 - ‖v‖ ^ 2 * ‖x‖ ^ 2) / ‖x‖ ^ 5 := by
  have hNorm := norm_ne_zero_iff.mpr hx
  simp only [radialCoulombForceFirst, zpow_neg]
  field_simp

/-- The diagonal Coulomb Hessian is bounded by (2lVert v\rVert^2/lVert x\rVert^3)
away from the collision. -/
theorem abs_radialCoulombForceFirst_le_two_div_norm_cube (v : Spatial) {x : Spatial} (hx : x ≠ 0) :
    |radialCoulombForceFirst v x| ≤ 2 * ‖v‖ ^ 2 / ‖x‖ ^ 3 := by
  have hR : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hSq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs, mul_pow] at hSq
  have hNum : |3 * ⟪v, x⟫_ℝ ^ 2 - ‖v‖ ^ 2 * ‖x‖ ^ 2| ≤ 2 * ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
    apply abs_le.mpr
    have hP : 0 ≤ ‖v‖ ^ 2 * ‖x‖ ^ 2 := by positivity
    constructor <;> nlinarith only [hSq, hP, sq_nonneg ⟪v, x⟫_ℝ]
  rw [radialCoulombForceFirst_as_fraction v hx, abs_div, abs_of_pos (pow_pos hR _)]
  calc
    _ ≤ (2 * ‖v‖ ^ 2 * ‖x‖ ^ 2) / ‖x‖ ^ 5 := div_le_div_of_nonneg_right hNum (by positivity)
    _ = _ := by field_simp [hR.ne']

/-- Positive dilation of the separation scales the radial Coulomb Hessian
by the exact inverse cube of the dilation. -/
theorem radialCoulombForceFirst_scale_pos (v : Spatial) {x : Spatial} (hx : x ≠ 0)
    {r : ℝ} (hr : 0 < r) : radialCoulombForceFirst v (r • x) = radialCoulombForceFirst v x / r ^ 3 := by
  rw [radialCoulombForceFirst_as_fraction v (smul_ne_zero hr.ne' hx), radialCoulombForceFirst_as_fraction v hx]
  simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  field_simp [hr.ne', norm_ne_zero_iff.mpr hx]

private theorem radialCoulombForceFirst_lower_near_unit_of_radius (e w : Spatial) (he : ‖e‖ = 1)
    {ε β : ℝ} (hε : ε < 1) (hβ : 0 ≤ β) (hw : ‖w‖ ≤ ε)
    (hNum : β * (1 + ε) ^ 5 ≤ 3 * (1 - ε) ^ 2 - (1 + ε) ^ 2) :
    e + w ≠ 0 ∧ β ≤ radialCoulombForceFirst e (e + w) := by
  let a := ⟪e, e + w⟫_ℝ
  let R := ‖e + w‖
  have hInner := abs_real_inner_le_norm e w
  rw [he, one_mul] at hInner
  have haLo : 1 - ε ≤ a := by
    dsimp only [a]
    rw [inner_add_right, real_inner_self_eq_norm_sq, he, one_pow]
    linarith only [(abs_le.mp (hInner.trans hw)).1]
  have hRhi : R ≤ 1 + ε := by
    have h := norm_add_le e w
    rw [he] at h
    exact h.trans (add_le_add_left hw 1)
  have hRlo : a ≤ R := by simpa only [a, R, he, one_mul] using real_inner_le_norm e (e + w)
  have hRpos : 0 < R := by linarith only [hε, haLo, hRlo]
  have hx : e + w ≠ 0 := norm_pos_iff.mp hRpos
  have ha₂ := pow_le_pow_left₀ (sub_nonneg.mpr hε.le) haLo 2
  have hR₂ := pow_le_pow_left₀ hRpos.le hRhi 2
  have hR₅ := pow_le_pow_left₀ hRpos.le hRhi 5
  refine ⟨hx, ?_⟩
  rw [radialCoulombForceFirst_as_fraction e hx, he, one_pow, one_mul]
  change β ≤ (3 * a ^ 2 - R ^ 2) / R ^ 5
  exact (le_div_iff₀ (pow_pos hRpos _)).mpr <|
    (mul_le_mul_of_nonneg_left hR₅ hβ).trans (hNum.trans (by linarith only [ha₂, hR₂]))

/-- Control of the radial diagonal Coulomb Hessian near a ray, with an
explicit relative radius and the corresponding lower constant. -/
theorem radialCoulombForceFirst_lower_near_ray_of_radius (e w : Spatial) (he : ‖e‖ = 1)
    {r ε β : ℝ} (hr : 0 < r) (hε : ε < 1) (hβ : 0 ≤ β) (hw : ‖w‖ ≤ ε * r)
    (hNum : β * (1 + ε) ^ 5 ≤ 3 * (1 - ε) ^ 2 - (1 + ε) ^ 2) :
    r • e + w ≠ 0 ∧ β / r ^ 3 ≤ radialCoulombForceFirst e (r • e + w) := by
  have hw' : ‖r⁻¹ • w‖ ≤ ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    calc
      _ ≤ r⁻¹ * (ε * r) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)
      _ = ε := by field_simp
  obtain ⟨hy, hLower⟩ := radialCoulombForceFirst_lower_near_unit_of_radius e (r⁻¹ • w) he hε hβ hw' hNum
  have hScale : r • (e + r⁻¹ • w) = r • e + w := by
    rw [smul_add, smul_inv_smul₀ hr.ne']
  rw [← hScale, radialCoulombForceFirst_scale_pos e hy hr]
  exact ⟨smul_ne_zero hr.ne' hy, div_le_div_of_nonneg_right hLower (by positivity)⟩

/-- At relative offset at most one quarter, any unit radial direction has
strictly positive Coulomb curvature, uniformly of order (r^{-3}). -/
theorem radialCoulombForceFirst_lower_near_ray_quarter (e w : Spatial) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r / 4) :
    r • e + w ≠ 0 ∧ 1 / (32 * r ^ 3) ≤ radialCoulombForceFirst e (r • e + w) := by
  have hw' : ‖w‖ ≤ (1 / 4 : ℝ) * r := by linarith only [hw]
  have h := radialCoulombForceFirst_lower_near_ray_of_radius e w he hr (by norm_num : (1 / 4 : ℝ) < 1)
    (by norm_num : 0 ≤ (1 / 32 : ℝ)) hw' (by norm_num)
  simpa only [div_div] using h

/-- A smaller relative offset gives the sharper constant one half. -/
theorem radialCoulombForceFirst_lower_near_ray (e w : Spatial) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r / 8) :
    r • e + w ≠ 0 ∧ 1 / (2 * r ^ 3) ≤ radialCoulombForceFirst e (r • e + w) := by
  have hw' : ‖w‖ ≤ (1 / 8 : ℝ) * r := by linarith only [hw]
  have h := radialCoulombForceFirst_lower_near_ray_of_radius e w he hr (by norm_num : (1 / 8 : ℝ) < 1)
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) hw' (by norm_num)
  simpa only [div_div] using h

/-- For one point in each rigid (r/8) core, the radial Coulomb curvature
has a common lower bound when the centres are separated by (r). -/
theorem radialCoulombForceFirst_lower_near_two_centres (c d z w : Spatial) {r : ℝ} (hr : 0 < r)
    (hcd : dist c d = r) (hz : dist z c ≤ r / 8) (hw : dist w d ≤ r / 8) :
    z ≠ w ∧ 1 / (32 * r ^ 3) ≤ radialCoulombForceFirst (r⁻¹ • (c - d)) (z - w) := by
  let e := r⁻¹ • (c - d)
  let offset := (z - c) - (w - d)
  have hNorm : ‖c - d‖ = r := (dist_eq_norm c d).symm.trans hcd
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hNorm, inv_mul_cancel₀ hr.ne']
  have hOff : ‖offset‖ ≤ r / 4 := by
    have h := norm_sub_le (z - c) (w - d)
    rw [← dist_eq_norm z c, ← dist_eq_norm w d] at h
    dsimp only [offset]
    linarith only [h, hz, hw]
  have hEq : r • e + offset = z - w := by
    dsimp only [e, offset]
    rw [smul_inv_smul₀ hr.ne']
    abel
  obtain ⟨hNe, hLower⟩ := radialCoulombForceFirst_lower_near_ray_quarter e offset he hr hOff
  rw [hEq] at hNe hLower
  exact ⟨sub_ne_zero.mp hNe, hLower⟩

/-- The exact mixed radial entry with arbitrary signed cutoff factors.
For two opposite block shifts the two factors have opposite signs. -/
theorem hasDerivAt_scaled_radialCoulombForce_at_zero (e x : Spatial) (a b : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => radialCoulombForce (a • e) (x + t • (b • e)))
      (a * b * radialCoulombForceFirst e x) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => b * t) b 0 := by
    simpa only [mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul b
  have hAt : x + (b * (0 : ℝ)) • e ≠ 0 := by simpa only [mul_zero, zero_smul, add_zero] using hx
  have h := ((hasDerivAt_radialCoulombForce e x hAt).comp (0 : ℝ) hLine).const_mul a
  convert h using 1
  · funext t
    simp only [Function.comp_apply, smul_smul, radialCoulombForce, real_inner_smul_left, mul_comm t b]
    ring
  · simp only [mul_zero, zero_smul, add_zero]
    ring

@[simp] theorem radialCoulombForceFirst_neg_sep (v x : Spatial) :
    radialCoulombForceFirst v (-x) = radialCoulombForceFirst v x := by
  simp only [radialCoulombForceFirst, inner_neg_right, norm_neg]
  ring

@[simp] theorem radialCoulombForceFirst_neg_dir (v x : Spatial) :
    radialCoulombForceFirst (-v) x = radialCoulombForceFirst v x := by
  simp only [radialCoulombForceFirst, inner_neg_left, norm_neg]
  ring

end Isomerization
