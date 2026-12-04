import Isomerization.ExteriorRadialHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section
namespace Isomerization

/-- The directional derivative of the Coulomb potential when the separation
displacement increases in direction `e`. -/
def radialCoulombForce (e x : Spatial) : ℝ := -⟪e, x⟫_ℝ * ‖x‖ ^ (-3 : ℤ)

/-- The second derivative of the Coulomb potential along the same line. -/
def radialCoulombForceFirst (e x : Spatial) : ℝ :=
  3 * ⟪e, x⟫_ℝ ^ 2 * ‖x‖ ^ (-5 : ℤ) - ‖e‖ ^ 2 * ‖x‖ ^ (-3 : ℤ)

/-- The third derivative of the Coulomb potential along the same line. -/
def radialCoulombForceSecond (e x : Spatial) : ℝ :=
  9 * ‖e‖ ^ 2 * ⟪e, x⟫_ℝ * ‖x‖ ^ (-5 : ℤ) -
    15 * ⟪e, x⟫_ℝ ^ 3 * ‖x‖ ^ (-7 : ℤ)

theorem contDiffOn_inverseNorm_three :
    ContDiffOn ℝ 3 (fun x : Spatial => ‖x‖⁻¹) {x | x ≠ 0} := by
  intro x hx
  have hx₀ : x ≠ 0 := hx
  exact ((contDiffAt_norm ℝ hx₀).inv (norm_ne_zero_iff.mpr hx₀)).contDiffWithinAt

private theorem hasFDerivAt_norm_zpow_off_zero (k : ℤ) {x : Spatial} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Spatial => ‖y‖ ^ k)
      (((k : ℝ) * ‖x‖ ^ (k - 2)) • innerSL ℝ x) x := by
  have hNorm : (‖x‖ ^ (2 : ℕ)) ^ ((k : ℝ) / 2 - 1) = ‖x‖ ^ (k - 2 : ℤ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  simpa only [Real.rpow_intCast, hNorm] using hasFDerivAt_norm_rpow_of_ne_zero (k : ℝ) hx

private theorem hasDerivAt_radialLine (e x : Spatial) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • e) e t := by
  simpa only [one_smul, zero_add] using (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const e)

private theorem hasDerivAt_radialLineNorm_zpow (e x : Spatial) (k : ℤ) {t : ℝ}
    (ht : x + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖x + s • e‖ ^ k)
      ((k : ℝ) * ‖x + t • e‖ ^ (k - 2) * ⟪e, x + t • e⟫_ℝ) t := by
  have h := (hasFDerivAt_norm_zpow_off_zero k ht).comp_hasDerivAt t (hasDerivAt_radialLine e x t)
  simpa only [Function.comp_apply, ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul,
    real_inner_comm (x + t • e) e] using h

private theorem hasDerivAt_radialLineInner (e x : Spatial) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪e, x + s • e⟫_ℝ) (‖e‖ ^ 2) t := by
  have h := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_radialLine e x t)
  simpa only [Function.comp_apply, innerSL_apply, real_inner_self_eq_norm_sq] using h

theorem hasDerivAt_inverseNorm_radialLine (e x : Spatial) {t : ℝ} (ht : x + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖x + s • e‖⁻¹) (radialCoulombForce e (x + t • e)) t := by
  convert hasDerivAt_radialLineNorm_zpow e x (-1) ht using 1
  · ext s
    simp
  · norm_num [radialCoulombForce]
    ring

theorem hasDerivAt_radialCoulombForce (e x : Spatial) {t : ℝ} (ht : x + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => radialCoulombForce e (x + s • e))
      (radialCoulombForceFirst e (x + t • e)) t := by
  have h := (hasDerivAt_radialLineInner e x t).neg.mul (hasDerivAt_radialLineNorm_zpow e x (-3) ht)
  convert h using 1
  norm_num [radialCoulombForceFirst]
  ring

theorem hasDerivAt_radialCoulombForceFirst (e x : Spatial) {t : ℝ} (ht : x + t • e ≠ 0) :
    HasDerivAt (fun s : ℝ => radialCoulombForceFirst e (x + s • e))
      (radialCoulombForceSecond e (x + t • e)) t := by
  have h := ((((hasDerivAt_radialLineInner e x t).pow 2).const_mul 3).mul
    (hasDerivAt_radialLineNorm_zpow e x (-5) ht)).sub
    ((hasDerivAt_radialLineNorm_zpow e x (-3) ht).const_mul (‖e‖ ^ 2))
  convert h using 1
  norm_num [radialCoulombForceSecond]
  ring

private theorem radialLine_eventually_ne_zero (e x : Spatial) {t : ℝ}
    (ht : x + t • e ≠ 0) : ∀ᶠ s : ℝ in 𝓝 t, x + s • e ≠ 0 := by
  have hCont : Continuous (fun s : ℝ => x + s • e) := continuous_const.add (continuous_id.smul continuous_const)
  exact hCont.continuousAt.eventually (isOpen_ne.eventually_mem ht)

/-- The derivatives are the iterated derivatives of the actual inverse
distance along a translation line. -/
theorem iteratedDeriv_inverseNorm_radialLine (e x : Spatial) {t : ℝ} (ht : x + t • e ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ => ‖x + s • e‖⁻¹) t = radialCoulombForceFirst e (x + t • e) ∧
      iteratedDeriv 3 (fun s : ℝ => ‖x + s • e‖⁻¹) t = radialCoulombForceSecond e (x + t • e) := by
  let V (s : ℝ) := ‖x + s • e‖⁻¹
  have hSecond {s : ℝ} (hs : x + s • e ≠ 0) :
      iteratedDeriv 2 V s = radialCoulombForceFirst e (x + s • e) := by
    have h₁ : deriv V =ᶠ[𝓝 s] fun y => radialCoulombForce e (x + y • e) :=
      (radialLine_eventually_ne_zero e x hs).mono fun y hy => (hasDerivAt_inverseNorm_radialLine e x hy).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₁.deriv_eq]
    exact (hasDerivAt_radialCoulombForce e x hs).deriv
  have h₂ : iteratedDeriv 2 V =ᶠ[𝓝 t] fun y => radialCoulombForceFirst e (x + y • e) :=
    (radialLine_eventually_ne_zero e x ht).mono fun _ hy => hSecond hy
  refine ⟨hSecond ht, ?_⟩
  change iteratedDeriv (2 + 1) V t = _
  rw [iteratedDeriv_succ, h₂.deriv_eq]
  exact (hasDerivAt_radialCoulombForceFirst e x ht).deriv

theorem radialCoulombForce_eq_fderiv_inverseNorm (e : Spatial) {x : Spatial} (hx : x ≠ 0) :
    radialCoulombForce e x = fderiv ℝ (fun y : Spatial => ‖y‖⁻¹) x e := by
  have h := congrArg (fun L : Spatial →L[ℝ] ℝ => L e) (hasFDerivAt_norm_zpow_off_zero (-1) hx).fderiv
  simp only [zpow_neg_one, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply] at h
  rw [real_inner_comm e x] at h
  rw [h, radialCoulombForce]
  norm_num
  ring

private theorem radialCoulombForceFirst_fraction (e : Spatial) (he : ‖e‖ = 1)
    {x : Spatial} (hx : x ≠ 0) :
    radialCoulombForceFirst e x = (3 * ⟪e, x⟫_ℝ ^ 2 - ‖x‖ ^ 2) / ‖x‖ ^ 5 := by
  have h := norm_ne_zero_iff.mpr hx
  simp only [radialCoulombForceFirst, he, one_pow, one_mul, zpow_neg]
  field_simp

private theorem neg_radialCoulombForceSecond_fraction (e : Spatial) (he : ‖e‖ = 1)
    {x : Spatial} (hx : x ≠ 0) :
    -radialCoulombForceSecond e x =
      (15 * ⟪e, x⟫_ℝ ^ 3 - 9 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / ‖x‖ ^ 7 := by
  have h := norm_ne_zero_iff.mpr hx
  simp only [radialCoulombForceSecond, he, one_pow, mul_one, zpow_neg]
  field_simp
  ring

/-- On the central ray the second and third derivatives have the exact
Coulomb constants. -/
theorem radialCoulombForce_central_derivatives (e : Spatial) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    radialCoulombForceFirst e (r • e) = 2 * r ^ (-3 : ℤ) ∧
      radialCoulombForceSecond e (r • e) = -6 * r ^ (-4 : ℤ) := by
  have hNorm : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hInner : ⟪e, r • e⟫_ℝ = r := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hx : r • e ≠ 0 := norm_pos_iff.mp (hNorm.symm ▸ hr)
  have h₂ := radialCoulombForceFirst_fraction e he hx
  have h₃ := neg_radialCoulombForceSecond_fraction e he hx
  rw [hNorm, hInner] at h₂ h₃
  constructor
  · rw [h₂, zpow_neg]
    field_simp [hr.ne']
    ring
  · have h : -radialCoulombForceSecond e (r • e) = 6 * r ^ (-4 : ℤ) := by
      rw [h₃, zpow_neg]
      field_simp [hr.ne']
      ring
    linarith only [h]

private theorem unit_near_radialCoulomb_bounds (e w : Spatial) (he : ‖e‖ = 1)
    (hw : ‖w‖ ≤ 1 / 100) :
    e + w ≠ 0 ∧ 1 ≤ radialCoulombForceFirst e (e + w) ∧ 3 ≤ -radialCoulombForceSecond e (e + w) := by
  let a := ⟪e, e + w⟫_ℝ
  let R := ‖e + w‖
  have hInner := abs_real_inner_le_norm e w
  rw [he, one_mul] at hInner
  have hI := abs_le.mp (hInner.trans hw)
  have haLo : (99 / 100 : ℝ) ≤ a := by
    dsimp [a]
    rw [inner_add_right, real_inner_self_eq_norm_sq, he, one_pow]
    linarith [hI.1]
  have haHi : a ≤ 101 / 100 := by
    dsimp [a]
    rw [inner_add_right, real_inner_self_eq_norm_sq, he, one_pow]
    linarith [hI.2]
  have hRhi : R ≤ 101 / 100 := by linarith [norm_add_le e w]
  have hRlo : a ≤ R := by simpa only [a, R, he, one_mul] using real_inner_le_norm e (e + w)
  have hRpos : 0 < R := by linarith
  have hx : e + w ≠ 0 := norm_pos_iff.mp hRpos
  have ha₂ := pow_le_pow_left₀ (by norm_num : 0 ≤ (99 / 100 : ℝ)) haLo 2
  have ha₃ := pow_le_pow_left₀ (by norm_num : 0 ≤ (99 / 100 : ℝ)) haLo 3
  have hR₂ := pow_le_pow_left₀ hRpos.le hRhi 2
  have hR₅ := pow_le_pow_left₀ hRpos.le hRhi 5
  have hR₇ := pow_le_pow_left₀ hRpos.le hRhi 7
  have hAR₂ := mul_le_mul haHi hR₂ (sq_nonneg R) (by norm_num : 0 ≤ (101 / 100 : ℝ))
  refine ⟨hx, ?_, ?_⟩
  · rw [radialCoulombForceFirst_fraction e he hx]
    change 1 ≤ (3 * a ^ 2 - R ^ 2) / R ^ 5
    apply (le_div_iff₀ (pow_pos hRpos _)).2
    norm_num at ha₂ hR₂ hR₅
    linarith
  · rw [neg_radialCoulombForceSecond_fraction e he hx]
    change 3 ≤ (15 * a ^ 3 - 9 * a * R ^ 2) / R ^ 7
    apply (le_div_iff₀ (pow_pos hRpos _)).2
    norm_num at ha₃ hR₇ hAR₂
    linarith

/-- On a fixed relative neighbourhood of a distant radial separation,
the exact first and signed second derivatives of the Coulomb force have
uniform lower bounds with the radial exponents. -/
theorem radialCoulombForce_derivative_bounds (e w : Spatial) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r / 100) :
    r • e + w ≠ 0 ∧ r ^ (-3 : ℤ) ≤ radialCoulombForceFirst e (r • e + w) ∧
      3 * r ^ (-4 : ℤ) ≤ -radialCoulombForceSecond e (r • e + w) := by
  let y := e + r⁻¹ • w
  have hw' : ‖r⁻¹ • w‖ ≤ (1 : ℝ) / 100 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    calc
      _ ≤ r⁻¹ * (r / 100) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)
      _ = _ := by rw [← mul_div_assoc, inv_mul_cancel₀ hr.ne']
  obtain ⟨hy, h₂, h₃⟩ := unit_near_radialCoulomb_bounds e (r⁻¹ • w) he hw'
  have hScale : r • y = r • e + w := by
    rw [show y = e + r⁻¹ • w from rfl, smul_add, smul_inv_smul₀ hr.ne']
  have hx : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have hR : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have h₂Scale : radialCoulombForceFirst e (r • y) =
      r ^ (-3 : ℤ) * radialCoulombForceFirst e y := by
    rw [radialCoulombForceFirst_fraction e he hx, radialCoulombForceFirst_fraction e he (x := y) hy]
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, zpow_neg]
    field_simp [hr.ne', hR]
  have h₃Scale : -radialCoulombForceSecond e (r • y) =
      r ^ (-4 : ℤ) * -radialCoulombForceSecond e y := by
    rw [neg_radialCoulombForceSecond_fraction e he hx, neg_radialCoulombForceSecond_fraction e he (x := y) hy]
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, zpow_neg]
    field_simp [hr.ne', hR]
  rw [← hScale, h₂Scale, h₃Scale]
  refine ⟨hx, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ (zpow_nonneg hr.le (-3))
  · rw [mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left h₃ (zpow_nonneg hr.le (-4))

private theorem real_increment_of_derivative_lower {f g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hDiff : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hLower : ∀ t ∈ Icc a b, C ≤ g t) :
    C * (b - a) ≤ f b - f a := by
  have hCont : ContinuousOn f (Icc a b) := fun t ht => (hDiff t ht).continuousAt.continuousWithinAt
  have hDifferentiable : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun t ht => (hDiff t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hDeriv (t : ℝ) (ht : t ∈ interior (Icc a b)) : C ≤ deriv f t := by
    rw [(hDiff t (interior_subset ht)).deriv]
    exact hLower t (interior_subset ht)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hCont hDifferentiable hDeriv
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab

private theorem radialCoulombForce_line_bounds (e w : Spatial) (he : ‖e‖ = 1)
    {r s L : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 L) (hw : ‖w‖ + L ≤ r / 100) :
    (r • e + w) + s • e ≠ 0 ∧
      r ^ (-3 : ℤ) ≤ radialCoulombForceFirst e ((r • e + w) + s • e) ∧
      3 * r ^ (-4 : ℤ) ≤ -radialCoulombForceSecond e ((r • e + w) + s • e) := by
  rw [add_assoc]
  apply radialCoulombForce_derivative_bounds e (w + s • e) he hr
  have h := norm_add_le w (s • e)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, he, mul_one] at h
  exact h.trans ((add_le_add_left hs.2 _).trans hw)

/-- Increasing the separation once increases the signed Coulomb force by
at least `ℓ / r³`. -/
theorem radialCoulombForce_first_difference_lower (e w : Spatial) (he : ‖e‖ = 1)
    {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) (hw : ‖w‖ + ℓ ≤ r / 100) :
    ℓ * r ^ (-3 : ℤ) ≤ radialCoulombForce e (r • e + w + ℓ • e) - radialCoulombForce e (r • e + w) := by
  let x := r • e + w
  have h := real_increment_of_derivative_lower
    (f := fun t : ℝ => radialCoulombForce e (x + t • e))
    (g := fun t : ℝ => radialCoulombForceFirst e (x + t • e))
    (C := r ^ (-3 : ℤ)) hℓ
    (fun t ht => hasDerivAt_radialCoulombForce e x (radialCoulombForce_line_bounds e w he hr ht hw).1)
    (fun t ht => (radialCoulombForce_line_bounds e w he hr ht hw).2.1)
  simpa only [x, sub_zero, zero_smul, add_zero, mul_comm] using h

/-- The four-point force difference with the positive sign chosen for the
electron repulsion. The two shifts may have unequal lengths. -/
theorem radialCoulombForce_double_difference_lower (e w : Spatial) (he : ‖e‖ = 1)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ‖w‖ + (a + b) ≤ r / 100) :
    3 * a * b * r ^ (-4 : ℤ) ≤
      radialCoulombForce e (r • e + w + a • e) + radialCoulombForce e (r • e + w + b • e) -
        radialCoulombForce e (r • e + w + (a + b) • e) - radialCoulombForce e (r • e + w) := by
  let x := r • e + w
  let F (t : ℝ) := radialCoulombForce e (x + t • e)
  let G (t : ℝ) := radialCoulombForceFirst e (x + t • e)
  have hF (t : ℝ) (ht : t ∈ Icc 0 (a + b)) : HasDerivAt F (G t) t :=
    hasDerivAt_radialCoulombForce e x (radialCoulombForce_line_bounds e w he hr ht hw).1
  have hG (t : ℝ) (ht : t ∈ Icc 0 (a + b)) :
      HasDerivAt (fun y => -G y) (-radialCoulombForceSecond e (x + t • e)) t :=
    (hasDerivAt_radialCoulombForceFirst e x (radialCoulombForce_line_bounds e w he hr ht hw).1).neg
  have hT {t : ℝ} (ht : t ∈ Icc 0 a) : t ∈ Icc 0 (a + b) := ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hb)⟩
  have hTB {t : ℝ} (ht : t ∈ Icc 0 a) : t + b ∈ Icc 0 (a + b) := ⟨add_nonneg ht.1 hb, add_le_add_right ht.2 b⟩
  have hSlope (t : ℝ) (ht : t ∈ Icc 0 a) : (3 * r ^ (-4 : ℤ)) * b ≤ G t - G (t + b) := by
    have hMem (s : ℝ) (hs : s ∈ Icc t (t + b)) : s ∈ Icc 0 (a + b) :=
      ⟨ht.1.trans hs.1, hs.2.trans (hTB ht).2⟩
    have h := real_increment_of_derivative_lower (f := fun y => -G y)
      (g := fun y => -radialCoulombForceSecond e (x + y • e)) (C := 3 * r ^ (-4 : ℤ))
      (le_add_of_nonneg_right hb) (fun s hs => hG s (hMem s hs))
      (fun s hs => (radialCoulombForce_line_bounds e w he hr (hMem s hs) hw).2.2)
    linarith only [show (3 * r ^ (-4 : ℤ)) * (t + b - t) = (3 * r ^ (-4 : ℤ)) * b by ring, h]
  have hDiff (t : ℝ) (ht : t ∈ Icc 0 a) :
      HasDerivAt (fun y => F y - F (y + b)) (G t - G (t + b)) t := by
    have hShift : HasDerivAt (fun y : ℝ => y + b) 1 t := by
      simpa only [add_zero] using (hasDerivAt_id t).add (hasDerivAt_const t b)
    have h := (hF (t + b) (hTB ht)).comp t hShift
    exact (hF t (hT ht)).sub (by simpa only [Function.comp_apply, mul_one] using h)
  have h := real_increment_of_derivative_lower ha hDiff hSlope
  simp only [F, x, sub_zero, zero_smul, add_zero, zero_add] at h
  linarith only [show (3 * r ^ (-4 : ℤ)) * b * a = 3 * a * b * r ^ (-4 : ℤ) by ring, h]

/-- Reversing the direction of the force reverses both finite-difference signs. -/
theorem radialCoulombForce_neg_direction (e x : Spatial) :
    radialCoulombForce (-e) x = -radialCoulombForce e x := by
  simp only [radialCoulombForce, inner_neg_left, neg_neg, neg_mul]

theorem radialCoulombForce_first_difference_upper_neg_direction (e w : Spatial) (he : ‖e‖ = 1)
    {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) (hw : ‖w‖ + ℓ ≤ r / 100) :
    radialCoulombForce (-e) (r • e + w + ℓ • e) - radialCoulombForce (-e) (r • e + w) ≤
      -(ℓ * r ^ (-3 : ℤ)) := by
  simp only [radialCoulombForce_neg_direction]
  linarith only [radialCoulombForce_first_difference_lower e w he hr hℓ hw]

theorem radialCoulombForce_double_difference_upper_neg_direction (e w : Spatial) (he : ‖e‖ = 1)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ‖w‖ + (a + b) ≤ r / 100) :
    radialCoulombForce (-e) (r • e + w + a • e) + radialCoulombForce (-e) (r • e + w + b • e) -
      radialCoulombForce (-e) (r • e + w + (a + b) • e) - radialCoulombForce (-e) (r • e + w) ≤
      -(3 * a * b * r ^ (-4 : ℤ)) := by
  simp only [radialCoulombForce_neg_direction]
  linarith only [radialCoulombForce_double_difference_lower e w he hr ha hb hw]

/-- Two particle shifts in the same coordinate direction enter their
relative displacement with opposite signs. -/
theorem radialCoulombForce_mixed_particle_difference_lower (e w : Spatial) (he : ‖e‖ = 1)
    {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ‖w‖ + a + 2 * b ≤ r / 100) :
    3 * a * b * r ^ (-4 : ℤ) ≤
      radialCoulombForce e (r • e + w + a • e - b • e) -
        radialCoulombForce e (r • e + w + a • e) -
        radialCoulombForce e (r • e + w - b • e) + radialCoulombForce e (r • e + w) := by
  have hOffset : ‖w - b • e‖ + (a + b) ≤ r / 100 := by
    have hNorm := norm_sub_le w (b • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, he, mul_one] at hNorm
    linarith
  have h := radialCoulombForce_double_difference_lower e (w - b • e) he hr ha hb hOffset
  have hA : r • e + (w - b • e) + a • e = r • e + w + a • e - b • e := by abel
  have hB : r • e + (w - b • e) + b • e = r • e + w := by abel
  have hAB : r • e + (w - b • e) + (a + b) • e = r • e + w + a • e := by rw [add_smul]; abel
  have hBase : r • e + (w - b • e) = r • e + w - b • e := by abel
  rw [hA, hB, hAB, hBase] at h
  linarith only [h]

/-- When a selected electron interacts with the nuclei of an empty
fragment, nonnegative nuclear charges add their first-difference bounds. -/
theorem radialCoulombForce_nuclear_difference_lower {ι : Type*} (I : Finset ι)
    (q : ι → ℝ) (w : ι → Spatial) (e : Spatial) (he : ‖e‖ = 1) {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (hq : ∀ i ∈ I, 0 ≤ q i) (hw : ∀ i ∈ I, ‖w i‖ + ℓ ≤ r / 100) :
    (∑ i ∈ I, q i) * ℓ * r ^ (-3 : ℤ) ≤
      ∑ i ∈ I, q i * (radialCoulombForce e (r • e + w i + ℓ • e) - radialCoulombForce e (r • e + w i)) := by
  rw [mul_assoc, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (radialCoulombForce_first_difference_lower e (w i) he hr hℓ (hw i hi)) (hq i hi)

end Isomerization
