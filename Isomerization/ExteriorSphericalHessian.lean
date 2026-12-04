import Isomerization.ExteriorHarmonicJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter
open scoped InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial column of the Hessian obtained by differentiating Euler's identity. -/
theorem radial_hessian_of_euler {f : E → ℝ} {k : ℝ} {x : E} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (hDf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hEuler : ∀ y, y ≠ 0 → fderiv ℝ f y y = k * f y) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v x = (k - 1) * fderiv ℝ f x v := by
  have hNear : (fun y => k * f y) =ᶠ[𝓝 x] (fun y => fderiv ℝ f y y) :=
    (IsOpen.eventually_mem isOpen_ne hx).mono fun y hy => (hEuler y hy).symm
  have hEval := hDf.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have hDeriv := (hEval.congr_of_eventuallyEq hNear).unique (hf.hasFDerivAt.const_mul k)
  have hAt := congrArg (fun L : E →L[ℝ] ℝ => L v) hDeriv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hAt
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq' hAt

/-- Normalize a straight line through a unit vector along a tangent direction. -/
def normalizedTangentArc (x v : E) (t : ℝ) : E := ‖x + t • v‖⁻¹ • (x + t • v)

private theorem norm_line_sq {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, hx, hv, mul_zero, mul_zero, add_zero,
    one_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norm_normalizedTangentArc {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0) (t : ℝ) :
    ‖normalizedTangentArc x v t‖ = 1 := by
  have hne : ‖x + t • v‖ ≠ 0 := by
    intro h
    have hPos : 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
    rw [← norm_line_sq hx hv t, h] at hPos
    norm_num at hPos
  rw [normalizedTangentArc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hne]

theorem normalizedTangentArc_zero {x v : E} (hx : ‖x‖ = 1) :
    normalizedTangentArc x v 0 = x := by simp [normalizedTangentArc, hx]

theorem normalizedTangentArc_derivatives {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0) :
    HasDerivAt (normalizedTangentArc x v) v 0 ∧
      HasDerivAt (deriv (normalizedTangentArc x v)) (-(‖v‖ ^ 2) • x) 0 := by
  let A : ℝ := ‖v‖ ^ 2
  let L (t : ℝ) := x + t • v
  let φ (t : ℝ) := 1 + t ^ 2 * A
  let B (t : ℝ) := φ t ^ (-(1 / 2) : ℝ)
  let B' (t : ℝ) := (-t * A) * φ t ^ (-(3 / 2) : ℝ)
  have hPos (t : ℝ) : 0 < φ t := by dsimp [φ, A]; positivity
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ (t : ℝ) : HasDerivAt φ (2 * t * A) t := by
    simpa [φ] using (((hasDerivAt_id t).pow 2).mul_const A).const_add 1
  have hB (t : ℝ) : HasDerivAt B (B' t) t := by
    convert (hφ t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hPos t).ne') using 1
    dsimp [B']
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    ring
  have hB' : HasDerivAt B' (-A) 0 := by
    have hLinear : HasDerivAt (fun t : ℝ => -t * A) (-A) 0 := by
      simpa only [id_eq, neg_mul, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const A).neg
    have hPower := (hφ 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (hPos 0).ne')
    convert hLinear.mul hPower using 1
    simp [φ]
  have hArc : normalizedTangentArc x v = (fun t => B t • L t) := by
    funext t
    change ‖L t‖⁻¹ • L t = (φ t ^ (-(1 / 2) : ℝ)) • L t
    have hNorm : ‖L t‖ ^ 2 = φ t := norm_line_sq hx hv t
    rw [Real.rpow_neg (hPos t).le, ← Real.sqrt_eq_rpow, ← hNorm, Real.sqrt_sq (norm_nonneg _)]
  have hArcD (t : ℝ) : HasDerivAt (normalizedTangentArc x v) (B t • v + B' t • L t) t :=
    hArc ▸ (hB t).fun_smul (hL t)
  have hArcD₀ : HasDerivAt (normalizedTangentArc x v) v 0 := by
    simpa [B, B', φ] using hArcD 0
  have hD : deriv (normalizedTangentArc x v) = (fun t => B t • v + B' t • L t) :=
    funext fun t => (hArcD t).deriv
  refine ⟨hArcD₀, ?_⟩
  rw [hD]
  simpa [B', φ, L, A] using ((hB 0).smul_const v).add (hB'.fun_smul (hL 0))

theorem differentiable_normalizedTangentArc {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0) :
    Differentiable ℝ (normalizedTangentArc x v) := by
  intro t
  have hLine : DifferentiableAt ℝ (fun s : ℝ => x + s • v) t := by fun_prop
  have hLineNE : x + t • v ≠ 0 := by
    intro h
    have hp : 0 < 1 + t ^ 2 * ‖v‖ ^ 2 := by positivity
    rw [← norm_line_sq hx hv, h, norm_zero] at hp
    norm_num at hp
  have hNormDiff := ((contDiffAt_norm ℝ hLineNE).differentiableAt (n := 1) le_rfl).comp t hLine
  exact (hNormDiff.inv (norm_ne_zero_iff.mpr hLineNE)).fun_smul hLine

/-- The second derivative of the unit-sphere restriction on a normalized
tangent line is the exterior Hessian's tangential quadratic form with the
radial Euler contribution removed. -/
theorem hasDerivAt_deriv_normalizedTangentArc_of_euler {f : E → ℝ} {k : ℝ} {x v : E}
    (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y)
    (hEuler : fderiv ℝ f x x = k * f x) :
    HasDerivAt (deriv (fun t => f (normalizedTangentArc x v t)))
      (fderiv ℝ (fderiv ℝ f) x v v - k * f x * ‖v‖ ^ 2) 0 := by
  let γ := normalizedTangentArc x v
  have hγ₀ : γ 0 = x := normalizedTangentArc_zero hx
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by simpa only [hx] using (one_ne_zero : (1 : ℝ) ≠ 0))
  have hγNE (t : ℝ) : γ t ≠ 0 := norm_ne_zero_iff.mp ((norm_normalizedTangentArc hx hv t).symm ▸ one_ne_zero)
  have hD : deriv (fun t => f (γ t)) = (fun t => fderiv ℝ f (γ t) (deriv γ t)) := by
    funext t
    exact (((hf _ (hγNE t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      ((differentiable_normalizedTangentArc hx hv) t).hasDerivAt).deriv
  obtain ⟨hFirst, hSecond⟩ := normalizedTangentArc_derivatives hx hv
  change HasDerivAt γ v 0 at hFirst
  change HasDerivAt (deriv γ) (-(‖v‖ ^ 2) • x) 0 at hSecond
  have hF' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf x hx').fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hAlong : HasDerivAt (fun t => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF'.hasFDerivAt hFirst hγ₀.symm
  change HasDerivAt (deriv (fun t => f (γ t))) _ 0
  rw [hD]
  convert hAlong.clm_apply hSecond using 1
  simp only [hγ₀, hFirst.deriv, map_smul, smul_eq_mul, hEuler]
  ring

theorem normalizedTangentArc_second_deriv_of_euler {f : E → ℝ} {k : ℝ} {x v : E}
    (hx : ‖x‖ = 1) (hv : ⟪x, v⟫_ℝ = 0)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y)
    (hEuler : fderiv ℝ f x x = k * f x) :
    deriv (deriv (fun t => f (normalizedTangentArc x v t))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v - k * f x * ‖v‖ ^ 2 :=
  (hasDerivAt_deriv_normalizedTangentArc_of_euler hx hv hf hEuler).deriv

end Isomerization
