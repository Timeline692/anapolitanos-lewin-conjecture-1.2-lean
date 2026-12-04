import Isomerization.ExteriorSphericalHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section
namespace Isomerization

private theorem second_deriv_nonpos_of_global_maximum {g : ℝ → ℝ} {d : ℝ}
    (hDiff : Differentiable ℝ g) (hMax : ∀ t, g t ≤ g 0) (hDeriv : HasDerivAt (deriv g) d 0) : d ≤ 0 := by
  by_contra! hd
  have hZero := (show IsLocalMax g 0 from Eventually.of_forall hMax).deriv_eq_zero
  have hSlope : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * deriv g t := by
    simpa only [mem_Ioi, zero_add, hZero, sub_zero, smul_eq_mul] using
      hDeriv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd)
  obtain ⟨u, hu, hPositive⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSlope
  let t := u / 2
  have ht₀ : 0 < t := half_pos hu
  have htu : t < u := half_lt_self hu
  obtain ⟨c, hc, hMean⟩ := exists_deriv_eq_slope g ht₀ hDiff.continuous.continuousOn hDiff.differentiableOn
  have hSign : 0 < deriv g c := (mul_pos_iff_of_pos_left (inv_pos.mpr hc.1)).mp
    (hPositive ⟨hc.1, hc.2.trans htu⟩)
  rw [hMean] at hSign
  exact (not_lt_of_ge (hMax t)) (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht₀)).mp hSign))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a positive spherical maximum of a smooth negatively homogeneous
potential, the Hessian is positive radially, negative on nonzero tangent
vectors, and has vanishing radial–tangential entries. -/
theorem exterior_hessian_signs_at_sphericalMaximum {f : E → ℝ} {k : ℝ} {x : E}
    (hx : ‖x‖ = 1) (hk : k < 0) (hValue : 0 < f x)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y)
    (hEuler : ∀ y, y ≠ 0 → fderiv ℝ f y y = k * f y)
    (hMax : ∀ y, ‖y‖ = 1 → f y ≤ f x) :
    let H := fderiv ℝ (fderiv ℝ f) x
    0 < H x x ∧ ∀ v : E, ⟪x, v⟫_ℝ = 0 →
      H v x = 0 ∧ H x v = 0 ∧ (v ≠ 0 → H v v < 0) := by
  intro H
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  have hF (y : E) (hy : y ≠ 0) : DifferentiableAt ℝ f y := (hf y hy).differentiableAt (by norm_num)
  have hF' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf x hx').fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hRadial (v : E) : H v x = (k - 1) * fderiv ℝ f x v := radial_hessian_of_euler hx' (hF x hx') hF' hEuler v
  refine ⟨?_, ?_⟩
  · rw [hRadial, hEuler x hx']
    exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hk hValue)
  intro v hv
  let γ := normalizedTangentArc x v
  let g := fun t => f (γ t)
  have hγ₀ : γ 0 = x := normalizedTangentArc_zero hx
  have hγNE (t : ℝ) : γ t ≠ 0 := norm_ne_zero_iff.mp ((norm_normalizedTangentArc hx hv t).symm ▸ one_ne_zero)
  have hMaxg (t : ℝ) : g t ≤ g 0 := by
    change f (γ t) ≤ f (γ 0)
    rw [hγ₀]
    exact hMax (γ t) (norm_normalizedTangentArc hx hv t)
  have hArc : HasDerivAt g (fderiv ℝ f x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 (hF x hx').hasFDerivAt
      (normalizedTangentArc_derivatives hx hv).1 hγ₀.symm
  have hTangential : fderiv ℝ f x v = 0 :=
    (show IsLocalMax g 0 from Eventually.of_forall hMaxg).hasDerivAt_eq_zero hArc
  have hMixed : H v x = 0 := by rw [hRadial, hTangential, mul_zero]
  have hEv : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
    (IsOpen.eventually_mem isOpen_ne hx').mono fun y hy => (hF y hy).hasFDerivAt
  have hSymm : H x v = H v x :=
    second_derivative_symmetric_of_eventually_of_real hEv hF'.hasFDerivAt x v
  refine ⟨hMixed, hSymm.trans hMixed, fun hv' => ?_⟩
  have hg : Differentiable ℝ g := fun t => (hF (γ t) (hγNE t)).comp t (differentiable_normalizedTangentArc hx hv t)
  have hSecond : HasDerivAt (deriv g) (H v v - k * f x * ‖v‖ ^ 2) 0 :=
    hasDerivAt_deriv_normalizedTangentArc_of_euler hx hv hf (hEuler x hx')
  have hBound := second_deriv_nonpos_of_global_maximum hg hMaxg hSecond
  have hStrict : k * f x * ‖v‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk hValue) (pow_pos (norm_pos_iff.mpr hv') _)
  exact (sub_nonpos.mp hBound).trans_lt hStrict

/-- At a negative spherical minimum the radial and tangential signs reverse. -/
theorem exterior_hessian_signs_at_sphericalMinimum {f : E → ℝ} {k : ℝ} {x : E}
    (hx : ‖x‖ = 1) (hk : k < 0) (hValue : f x < 0)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y)
    (hEuler : ∀ y, y ≠ 0 → fderiv ℝ f y y = k * f y)
    (hMin : ∀ y, ‖y‖ = 1 → f x ≤ f y) :
    let H := fderiv ℝ (fderiv ℝ f) x
    H x x < 0 ∧ ∀ v : E, ⟪x, v⟫_ℝ = 0 →
      H v x = 0 ∧ H x v = 0 ∧ (v ≠ 0 → 0 < H v v) := by
  let g := fun y => -f y
  have hEulerNeg (y : E) (hy : y ≠ 0) : fderiv ℝ g y y = k * g y := by
    simp only [g, fderiv_fun_neg, ContinuousLinearMap.neg_apply, hEuler y hy, mul_neg]
  have hNeg := exterior_hessian_signs_at_sphericalMaximum (f := g) hx hk (neg_pos.mpr hValue)
    (fun y hy => (hf y hy).neg) hEulerNeg (fun y hy => neg_le_neg (hMin y hy))
  have hNegDeriv : fderiv ℝ g = fun y => -fderiv ℝ f y := funext fun _ => fderiv_fun_neg
  have hNegHess (v w : E) : fderiv ℝ (fderiv ℝ g) x v w = -fderiv ℝ (fderiv ℝ f) x v w := by
    rw [hNegDeriv, fderiv_fun_neg, ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply]
  simpa only [hNegHess, neg_pos, neg_eq_zero, neg_lt_zero] using hNeg

end Isomerization
