import Isomerization.ExteriorHarmonicJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter
open scoped InnerProductSpace Topology

noncomputable section
namespace Isomerization

/-- The evaluated product rule for the second Fréchet derivative. -/
theorem fderiv_fderiv_mul_apply_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x u v =
      f x * fderiv ℝ (fderiv ℝ g) x u v + g x * fderiv ℝ (fderiv ℝ f) x u v +
        fderiv ℝ f x u * fderiv ℝ g x v + fderiv ℝ g x u * fderiv ℝ f x v := by
  have hNear : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun y hy =>
      ((hy.1.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
        (hy.2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hf₁ := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hg₁ := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have hf₂ := ((hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hg₂ := ((hg.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have h := ((hf₁.fun_smul hg₂).add (hg₁.fun_smul hf₂)).congr_of_eventuallyEq hNear
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

variable {E : Type*} [NormedAddCommGroup E]

private theorem norm_rpow_eq_sq_rpow (ℓ : ℝ) :
    (fun y : E => ‖y‖ ^ ℓ) = fun y => (‖y‖ ^ (2 : ℕ)) ^ (ℓ / 2) := by
  funext y
  rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

variable [InnerProductSpace ℝ E]

/-- Differentiate the radial power through the squared norm off the origin. -/
theorem hasFDerivAt_norm_rpow_of_ne_zero (ℓ : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖ ^ ℓ)
      ((ℓ * (‖x‖ ^ (2 : ℕ)) ^ (ℓ / 2 - 1)) • innerSL ℝ x) x := by
  rw [norm_rpow_eq_sq_rpow]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := ℓ / 2)
    (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  convert h using 1
  ext w
  simp only [two_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The Hessian of a real radial power at a unit vector. -/
theorem fderiv_fderiv_norm_rpow_unit_apply (ℓ : ℝ) {x : E} (hx : ‖x‖ = 1) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ ℓ)) x u v =
      ℓ * (ℓ - 2) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ + ℓ * ⟪u, v⟫_ℝ := by
  have hxNe : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  let A (y : E) := ℓ * (‖y‖ ^ (2 : ℕ)) ^ (ℓ / 2 - 1)
  have hNear : fderiv ℝ (fun y : E => ‖y‖ ^ ℓ) =ᶠ[𝓝 x] fun y => A y • innerSL ℝ y :=
    (IsOpen.eventually_mem isOpen_ne hxNe).mono fun _ hy => (hasFDerivAt_norm_rpow_of_ne_zero ℓ hy).fderiv
  have hA : HasFDerivAt A ((ℓ * (ℓ - 2)) • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const (p := ℓ / 2 - 1)
      (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hxNe)))
    convert h.const_mul ℓ using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hx, one_pow, Real.one_rpow, mul_one]
    ring
  have hCLM : HasFDerivAt (fun y : E => innerSL ℝ y) (innerSL ℝ (E := E)) x :=
    (innerSL ℝ (E := E)).hasFDerivAt
  rw [((hA.fun_smul hCLM).congr_of_eventuallyEq hNear).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply, A, hx, one_pow, Real.one_rpow, mul_one]
  ring

/-- The unit-sphere first derivative, here with the exterior potential's integer exponent. -/
theorem fderiv_norm_zpow_unit (ℓ : ℤ) {x : E} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : E => ‖y‖ ^ ℓ) x = (ℓ : ℝ) • innerSL ℝ x := by
  have hxNe : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  simpa only [Real.rpow_intCast, hx, one_pow, Real.one_rpow, mul_one] using
    (hasFDerivAt_norm_rpow_of_ne_zero (ℓ : ℝ) hxNe).fderiv

/-- The unit-sphere Hessian of an integer radial power. -/
theorem fderiv_fderiv_norm_zpow_unit_apply (ℓ : ℤ) {x : E} (hx : ‖x‖ = 1) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => ‖y‖ ^ ℓ)) x u v =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ + (ℓ : ℝ) * ⟪u, v⟫_ℝ := by
  simpa only [Real.rpow_intCast] using fderiv_fderiv_norm_rpow_unit_apply (ℓ : ℝ) hx u v

end Isomerization
