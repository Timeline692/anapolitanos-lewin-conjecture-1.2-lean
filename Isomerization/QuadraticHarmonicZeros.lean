import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-- A quadratic form on three-space, with the six entries of its symmetric matrix. -/
def spatialQuadratic (a b c d e f : ℝ) (x : Spatial) : ℝ :=
  a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 + 2 * d * x 0 * x 1 +
    2 * e * x 0 * x 2 + 2 * f * x 1 * x 2

theorem spatialQuadratic_smul (a b c d e f : ℝ) (x : Spatial) (t : ℝ) :
    spatialQuadratic a b c d e f (t • x) = t ^ 2 * spatialQuadratic a b c d e f x := by
  simp only [spatialQuadratic, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 1800000 in
theorem contDiff_spatialQuadratic (a b c d e f : ℝ) : ContDiff ℝ 2 (spatialQuadratic a b c d e f) := by
  have hcoord (j : Fin 3) : ContDiff ℝ 2 (fun p : Spatial => p j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hconst (t : ℝ) : ContDiff ℝ 2 (fun _ : Spatial => t) := contDiff_const
  have hA := (hconst a).mul ((hcoord 0).pow 2)
  have hB := (hconst b).mul ((hcoord 1).pow 2)
  have hC := (hconst c).mul ((hcoord 2).pow 2)
  have hD := ((hconst (2 * d)).mul (hcoord 0)).mul (hcoord 1)
  have hE := ((hconst (2 * e)).mul (hcoord 0)).mul (hcoord 2)
  have hF := ((hconst (2 * f)).mul (hcoord 1)).mul (hcoord 2)
  unfold spatialQuadratic
  exact hA.add hB |>.add hC |>.add hD |>.add hE |>.add hF

set_option maxHeartbeats 2000000 in
theorem fderiv_spatialQuadratic_apply (a b c d e f : ℝ) (x y : Spatial) :
    fderiv ℝ (spatialQuadratic a b c d e f) x y =
      2 * ((a * x 0 + d * x 1 + e * x 2) * y 0 +
        (d * x 0 + b * x 1 + f * x 2) * y 1 + (e * x 0 + f * x 1 + c * x 2) * y 2) := by
  have hcoord (j : Fin 3) : HasFDerivAt (fun p : Spatial => p j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)
  have h := ((((((hcoord 0).pow 2).const_mul a).add (((hcoord 1).pow 2).const_mul b)).add
    (((hcoord 2).pow 2).const_mul c)).add (((hcoord 0).const_mul (2 * d)).fun_mul (hcoord 1))).add
    (((hcoord 0).const_mul (2 * e)).fun_mul (hcoord 2))
  have h := h.add (((hcoord 1).const_mul (2 * f)).fun_mul (hcoord 2))
  change HasFDerivAt (spatialQuadratic a b c d e f) _ x at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, PiLp.proj_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem two_by_two_kernel {a b d u v : ℝ} (h : a * b - d ^ 2 ≠ 0)
    (h₁ : a * u + d * v = 0) (h₂ : d * u + b * v = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a * b - d ^ 2) * u = 0 by linear_combination b * h₁ - d * h₂)).resolve_left h
  · apply (mul_eq_zero.mp (show (a * b - d ^ 2) * v = 0 by linear_combination a * h₂ - d * h₁)).resolve_left h

private theorem principal_minor_ne_zero {a b c d e f : ℝ} (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    a * b - d ^ 2 ≠ 0 ∨ a * c - e ^ 2 ≠ 0 ∨ b * c - f ^ 2 ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hab, hac, hbc⟩ := h
  have hSum : a ^ 2 + b ^ 2 + c ^ 2 + 2 * (d ^ 2 + e ^ 2 + f ^ 2) = 0 := by
    linear_combination (a + b + c) * hTrace - 2 * hab - 2 * hac - 2 * hbc
  exact hNonzero ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem proportional_coordinates {a b d e f u v w u' v' w' : ℝ}
    (hDet : a * b - d ^ 2 ≠ 0)
    (h₁ : a * u + d * v + e * w = 0) (h₂ : d * u + b * v + f * w = 0)
    (h₁' : a * u' + d * v' + e * w' = 0) (h₂' : d * u' + b * v' + f * w' = 0)
    (h : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) :
    ∃ t : ℝ, u' = t * u ∧ v' = t * v ∧ w' = t * w := by
  have hw : w ≠ 0 := by
    intro hw
    obtain ⟨hu, hv⟩ := two_by_two_kernel hDet (by simpa only [hw, mul_zero, add_zero] using h₁)
      (by simpa only [hw, mul_zero, add_zero] using h₂)
    exact h ⟨hu, hv, hw⟩
  let t := w' / w
  have hw' : w' = t * w := (div_mul_cancel₀ w' hw).symm
  obtain ⟨hu, hv⟩ := two_by_two_kernel hDet
    (show a * (u' - t * u) + d * (v' - t * v) = 0 by
      linear_combination h₁' - t * h₁ - e * hw')
    (show d * (u' - t * u) + b * (v' - t * v) = 0 by
      linear_combination h₂' - t * h₂ - f * hw')
  exact ⟨t, sub_eq_zero.mp hu, sub_eq_zero.mp hv, hw'⟩

/-- For a nonzero trace-free quadratic form, two unit vectors in its
symmetric matrix kernel agree up to sign. -/
theorem unit_quadric_kernel_eq_or_eq_neg {a b c d e f : ℝ}
    (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0))
    {x y : Spatial} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx₀ : a * x 0 + d * x 1 + e * x 2 = 0)
    (hx₁ : d * x 0 + b * x 1 + f * x 2 = 0)
    (hx₂ : e * x 0 + f * x 1 + c * x 2 = 0)
    (hy₀ : a * y 0 + d * y 1 + e * y 2 = 0)
    (hy₁ : d * y 0 + b * y 1 + f * y 2 = 0)
    (hy₂ : e * y 0 + f * y 1 + c * y 2 = 0) : y = x ∨ y = -x := by
  have hxNZ (h₀ : x 0 = 0) (h₁ : x 1 = 0) (h₂ : x 2 = 0) : False := by
    have hzero : x = 0 := PiLp.ext fun j => by fin_cases j <;> assumption
    rw [hzero, norm_zero] at hx
    norm_num at hx
  have hCollinear : ∃ t : ℝ, y 0 = t * x 0 ∧ y 1 = t * x 1 ∧ y 2 = t * x 2 := by
    rcases principal_minor_ne_zero hTrace hNonzero with hDet | hDet | hDet
    · exact proportional_coordinates hDet hx₀ hx₁ hy₀ hy₁ (fun ⟨h₀, h₁, h₂⟩ => hxNZ h₀ h₁ h₂)
    · have h₀ : a * x 0 + e * x 2 + d * x 1 = 0 := by linear_combination hx₀
      have h₂ : e * x 0 + c * x 2 + f * x 1 = 0 := by linear_combination hx₂
      have h₀' : a * y 0 + e * y 2 + d * y 1 = 0 := by linear_combination hy₀
      have h₂' : e * y 0 + c * y 2 + f * y 1 = 0 := by linear_combination hy₂
      obtain ⟨t, g₀, g₂, g₁⟩ := proportional_coordinates hDet h₀ h₂ h₀' h₂'
        (fun ⟨g₀, g₂, g₁⟩ => hxNZ g₀ g₁ g₂)
      exact ⟨t, g₀, g₁, g₂⟩
    · have h₁ : b * x 1 + f * x 2 + d * x 0 = 0 := by linear_combination hx₁
      have h₂ : f * x 1 + c * x 2 + e * x 0 = 0 := by linear_combination hx₂
      have h₁' : b * y 1 + f * y 2 + d * y 0 = 0 := by linear_combination hy₁
      have h₂' : f * y 1 + c * y 2 + e * y 0 = 0 := by linear_combination hy₂
      obtain ⟨t, g₁, g₂, g₀⟩ := proportional_coordinates hDet h₁ h₂ h₁' h₂'
        (fun ⟨g₁, g₂, g₀⟩ => hxNZ g₀ g₁ g₂)
      exact ⟨t, g₀, g₁, g₂⟩
  obtain ⟨t, ht₀, ht₁, ht₂⟩ := hCollinear
  have hScale : y = t • x := PiLp.ext fun j => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> assumption
  rw [hScale, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_eq (by norm_num : 0 ≤ (1 : ℝ))] at hy
  rcases hy with rfl | rfl
  · exact Or.inl (hScale.trans (one_smul ℝ x))
  · exact Or.inr (hScale.trans (neg_one_smul ℝ x))

private theorem spatialQuadratic_fderiv_eq_zero_of_spherical_singular
    {a b c d e f : ℝ} {x : Spatial} (hx : ‖x‖ = 1) (hZero : spatialQuadratic a b c d e f x = 0)
    (hTangent : ∀ y : Spatial, ⟪x, y⟫_ℝ = 0 → fderiv ℝ (spatialQuadratic a b c d e f) x y = 0) :
    fderiv ℝ (spatialQuadratic a b c d e f) x = 0 := by
  have hRadial : fderiv ℝ (spatialQuadratic a b c d e f) x x = 0 := by
    rw [fderiv_spatialQuadratic_apply]
    unfold spatialQuadratic at hZero
    linear_combination 2 * hZero
  ext y
  let t := ⟪x, y⟫_ℝ
  have hOrthogonal : ⟪x, y - t • x⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
    exact sub_self t
  have h := hTangent (y - t • x) hOrthogonal
  simpa only [map_sub, map_smul, hRadial, smul_zero, sub_zero, ContinuousLinearMap.zero_apply] using h

private theorem spatialQuadratic_fderiv_zero_rows {a b c d e f : ℝ} {x : Spatial}
    (h : fderiv ℝ (spatialQuadratic a b c d e f) x = 0) :
    a * x 0 + d * x 1 + e * x 2 = 0 ∧ d * x 0 + b * x 1 + f * x 2 = 0 ∧
      e * x 0 + f * x 1 + c * x 2 = 0 := by
  have row (j : Fin 3) := congrArg (fun L : Spatial →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h
  have h₀ := row 0
  have h₁ := row 1
  have h₂ := row 2
  simp only [ContinuousLinearMap.zero_apply, fderiv_spatialQuadratic_apply, EuclideanSpace.single_apply] at h₀ h₁ h₂
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h₀ h₁ h₂
  exact ⟨by linarith only [h₀], by linarith only [h₁], by linarith only [h₂]⟩

set_option maxHeartbeats 2400000 in
/-- The constant Hessian of a nonzero spatial quadratic never vanishes. -/
theorem spatialQuadratic_hessian_ne_zero {a b c d e f : ℝ} (x : Spatial)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    fderiv ℝ (fderiv ℝ (spatialQuadratic a b c d e f)) x ≠ 0 := by
  intro hHess
  let Q := spatialQuadratic a b c d e f
  have hDiff : DifferentiableAt ℝ (fderiv ℝ Q) x :=
    (((contDiff_spatialQuadratic a b c d e f).contDiffAt (x := x)).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hFixed (y : Spatial) : fderiv ℝ Q y = 0 := by
    have hSym (z : Spatial) : fderiv ℝ Q y z = fderiv ℝ Q z y := by
      simp only [Q, fderiv_spatialQuadratic_apply]
      ring
    have h₀ : HasFDerivAt (𝕜 := ℝ) (fun z => fderiv ℝ Q z y) 0 x := by
      simpa [show fderiv ℝ (fderiv ℝ Q) x = 0 from hHess] using
        hDiff.hasFDerivAt.clm_apply (hasFDerivAt_const y x)
    exact (fderiv ℝ Q y).hasFDerivAt.unique
      (h₀.congr_of_eventuallyEq (Filter.Eventually.of_forall hSym))
  have h₀ := spatialQuadratic_fderiv_zero_rows (hFixed (EuclideanSpace.single 0 1))
  have h₁ := spatialQuadratic_fderiv_zero_rows (hFixed (EuclideanSpace.single 1 1))
  have h₂ := spatialQuadratic_fderiv_zero_rows (hFixed (EuclideanSpace.single 2 1))
  norm_num [EuclideanSpace.single_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h₀ h₁ h₂
  exact hNonzero ⟨h₀.1, h₁.2.1, h₂.2.2, h₀.2.1, h₀.2.2, h₁.2.2⟩

/-- A nonzero harmonic quadratic has at most one antipodal pair of singular
zeros on the unit sphere. Singular means the tangent differential vanishes. -/
theorem finite_spherical_singularZeros_spatialQuadratic {a b c d e f : ℝ}
    (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    Set.Finite {x : Spatial | ‖x‖ = 1 ∧ spatialQuadratic a b c d e f x = 0 ∧
      ∀ y : Spatial, ⟪x, y⟫_ℝ = 0 → fderiv ℝ (spatialQuadratic a b c d e f) x y = 0} := by
  let s := {x : Spatial | ‖x‖ = 1 ∧ spatialQuadratic a b c d e f x = 0 ∧
    ∀ y : Spatial, ⟪x, y⟫_ℝ = 0 → fderiv ℝ (spatialQuadratic a b c d e f) x y = 0}
  change s.Finite
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx, hZero, hTangent⟩ := hs
    obtain ⟨hx₀, hx₁, hx₂⟩ := spatialQuadratic_fderiv_zero_rows
      (spatialQuadratic_fderiv_eq_zero_of_spherical_singular hx hZero hTangent)
    apply ((Set.finite_singleton (-x)).insert x).subset
    intro y hy
    obtain ⟨hy, hZero, hTangent⟩ := hy
    obtain ⟨hy₀, hy₁, hy₂⟩ := spatialQuadratic_fderiv_zero_rows
      (spatialQuadratic_fderiv_eq_zero_of_spherical_singular hy hZero hTangent)
    exact Set.mem_insert_iff.mpr ((unit_quadric_kernel_eq_or_eq_neg hTrace hNonzero hx hy
      hx₀ hx₁ hx₂ hy₀ hy₁ hy₂).imp_right Set.mem_singleton_iff.mpr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact Set.finite_empty

end Isomerization
