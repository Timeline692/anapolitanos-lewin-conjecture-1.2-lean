import Isomerization.ExteriorSphericalHessian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_orthonormalPair_linearCombination {e₁ e₂ : E}
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hOrth : ⟪e₁, e₂⟫_ℝ = 0)
    (a b : ℝ) (hab : a^2 + b^2 = 1) : ‖a • e₁ + b • e₂‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, h₁, h₂, mul_one,
    real_inner_smul_left, real_inner_smul_right, hOrth, mul_zero, add_zero, sq_abs, one_pow] using hab

/-- On a unit circle in a harmonic plane, the radial and angular first
derivatives of a homogeneous function have constant sum of squares. -/
theorem harmonicHomogeneousCircle_first_jet_norm_sq (P : E → ℝ) (d : ℝ)
    (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hOrth : ⟪e₁, e₂⟫_ℝ = 0)
    (hSmooth : ContDiff ℝ 2 P)
    (hEuler : ∀ x ≠ 0, fderiv ℝ P x x = d * P x)
    (hHarmonic : ∀ x, fderiv ℝ (fderiv ℝ P) x e₁ e₁ + fderiv ℝ (fderiv ℝ P) x e₂ e₂ = 0)
    (t : ℝ) :
    let u := Real.cos t • e₁ + Real.sin t • e₂
    let v := -Real.sin t • e₁ + Real.cos t • e₂
    (fderiv ℝ P u u)^2 + (fderiv ℝ P u v)^2 =
      (d * P e₁)^2 + (fderiv ℝ P e₁ e₂)^2 := by
  let γ (s : ℝ) : E := Real.cos s • e₁ + Real.sin s • e₂
  let η (s : ℝ) : E := -Real.sin s • e₁ + Real.cos s • e₂
  let H := fderiv ℝ (fderiv ℝ P)
  let g (s : ℝ) : ℝ := P (γ s)
  let g' (s : ℝ) : ℝ := fderiv ℝ P (γ s) (η s)
  have hNorm (s : ℝ) : ‖γ s‖ = 1 :=
    norm_orthonormalPair_linearCombination h₁ h₂ hOrth _ _ (Real.cos_sq_add_sin_sq s)
  have hNe (s : ℝ) : γ s ≠ 0 := norm_ne_zero_iff.mp ((hNorm s).trans_ne one_ne_zero)
  have hγ (s : ℝ) : HasDerivAt γ (η s) s :=
    ((Real.hasDerivAt_cos s).smul_const e₁).add ((Real.hasDerivAt_sin s).smul_const e₂)
  have hη (s : ℝ) : HasDerivAt η (-γ s) s := by
    have h := (((Real.hasDerivAt_sin s).neg.smul_const e₁).add ((Real.hasDerivAt_cos s).smul_const e₂))
    change HasDerivAt η (-Real.cos s • e₁ + -Real.sin s • e₂) s at h
    simpa only [γ, neg_add_rev, neg_smul, add_comm] using h
  have hDiff : Differentiable ℝ P := hSmooth.differentiable (by norm_num)
  have hDiff' : Differentiable ℝ (fderiv ℝ P) :=
    (hSmooth.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hg (s : ℝ) : HasDerivAt g (g' s) s :=
    (hDiff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hRot (x : E) (s : ℝ) :
      H x (γ s) (γ s) + H x (η s) (η s) =
        (Real.cos s ^ 2 + Real.sin s ^ 2) * (H x e₁ e₁ + H x e₂ e₂) := by
    simp only [γ, η, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  have hg' (s : ℝ) : HasDerivAt g' (-(d^2) * g s) s := by
    have hAlong := (hDiff' (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hRadial : H (γ s) (γ s) (γ s) = (d - 1) * (d * g s) := by
      rw [radial_hessian_of_euler (hNe s) (hDiff _) (hDiff' _) hEuler, hEuler _ (hNe s)]
    have hTangent := hRot (γ s) s
    rw [Real.cos_sq_add_sin_sq, one_mul, hHarmonic, hRadial] at hTangent
    convert hAlong.clm_apply (hη s) using 1
    rw [map_neg]
    change -(d^2) * g s = H (γ s) (η s) (η s) + -(fderiv ℝ P (γ s) (γ s))
    rw [hEuler _ (hNe s), show P (γ s) = g s from rfl]
    linear_combination -hTangent
  let C (s : ℝ) : ℝ := (d * g s)^2 + (g' s)^2
  have hC (s : ℝ) : HasDerivAt C 0 s := by
    convert (((hg s).const_mul d).pow 2).add ((hg' s).pow 2) using 1
    ring
  have hConst : C t = C 0 := is_const_of_deriv_eq_zero
    (fun s => (hC s).differentiableAt) (fun s => (hC s).deriv) t 0
  change (fderiv ℝ P (γ t) (γ t))^2 + (g' t)^2 =
    (d * P e₁)^2 + (fderiv ℝ P e₁ e₂)^2
  rw [hEuler _ (hNe t)]
  simpa [C, g, g', γ, η] using hConst

/-- A homogeneous harmonic function nonzero at a point of a great circle
has a quantitatively nonvanishing first differential on the whole circle. -/
theorem harmonicHomogeneousCircle_first_jet_lower_bound (P : E → ℝ) {d : ℝ} (hd : d ≠ 0)
    (e₁ e₂ : E) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (hOrth : ⟪e₁, e₂⟫_ℝ = 0)
    (hSmooth : ContDiff ℝ 2 P)
    (hEuler : ∀ x ≠ 0, fderiv ℝ P x x = d * P x)
    (hHarmonic : ∀ x, fderiv ℝ (fderiv ℝ P) x e₁ e₁ + fderiv ℝ (fderiv ℝ P) x e₂ e₂ = 0)
    (hNonzero : P e₁ ≠ 0) :
    ∃ c > 0, ∀ t : ℝ, c ≤ ‖fderiv ℝ P (Real.cos t • e₁ + Real.sin t • e₂)‖ := by
  let c := |d * P e₁| / 2
  refine ⟨c, half_pos (abs_pos.mpr (mul_ne_zero hd hNonzero)), ?_⟩
  intro t
  let u := Real.cos t • e₁ + Real.sin t • e₂
  let v := -Real.sin t • e₁ + Real.cos t • e₂
  let L := fderiv ℝ P u
  have hu : ‖u‖ = 1 :=
    norm_orthonormalPair_linearCombination h₁ h₂ hOrth _ _ (Real.cos_sq_add_sin_sq t)
  have hv : ‖v‖ = 1 :=
    norm_orthonormalPair_linearCombination h₁ h₂ hOrth _ _ (by simp only [neg_sq, Real.sin_sq_add_cos_sq])
  have hBound (w : E) (hw : ‖w‖ = 1) : (L w)^2 ≤ ‖L‖^2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg L)]
    simpa only [Real.norm_eq_abs, hw, mul_one] using L.le_opNorm w
  have hEq : (L u)^2 + (L v)^2 = (d * P e₁)^2 + (fderiv ℝ P e₁ e₂)^2 :=
    harmonicHomogeneousCircle_first_jet_norm_sq P d e₁ e₂ h₁ h₂ hOrth hSmooth hEuler hHarmonic t
  change c ≤ ‖L‖
  apply le_of_sq_le_sq _ (norm_nonneg L)
  dsimp only [c]
  rw [div_pow, sq_abs]
  nlinarith only [hEq, hBound u hu, hBound v hv, sq_nonneg ‖L‖, sq_nonneg (fderiv ℝ P e₁ e₂)]

end Isomerization
