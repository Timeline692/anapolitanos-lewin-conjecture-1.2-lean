import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter
open scoped Topology

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating positive integer-power homogeneity along a radial line
gives the Euler identity, including for negative degrees. -/
theorem euler_fderiv_of_zpow_homogeneous {f : E → ℝ} {k : ℤ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hHom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ k * f x) :
    fderiv ℝ f x x = (k : ℝ) * f x := by
  have hRay : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hf.hasFDerivAt hRay (one_smul ℝ x).symm
  have h₂ : HasDerivAt (fun t : ℝ => t ^ k * f x) ((k : ℝ) * f x) 1 := by
    simpa only [one_zpow, mul_one] using (hasDerivAt_zpow k (1 : ℝ) (Or.inl one_ne_zero)).mul_const (f x)
  have hpos : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := Ioi_mem_nhds zero_lt_one
  have hNear : (fun t : ℝ => t ^ k * f x) =ᶠ[𝓝 1] (f ∘ fun t : ℝ => t • x) :=
    hpos.mono fun t ht => (hHom t ht).symm
  exact (h₁.congr_of_eventuallyEq hNear).unique h₂

/-- A vanishing Hessian at a point away from the origin forces the value and
first differential to vanish when the Euler degree differs from zero and one. -/
theorem eq_zero_and_fderiv_eq_zero_of_euler_hessian_zero {f : E → ℝ} {k : ℝ} {x : E}
    (hx : x ≠ 0) (hk₀ : k ≠ 0) (hk₁ : k ≠ 1)
    (hEuler : ∀ y : E, y ≠ 0 → fderiv ℝ f y y = k * f y)
    (hf : DifferentiableAt ℝ f x) (hDf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (hHess : fderiv ℝ (fderiv ℝ f) x = 0) : f x = 0 ∧ fderiv ℝ f x = 0 := by
  have hNear : (fun y => k * f y) =ᶠ[𝓝 x] (fun y => fderiv ℝ f y y) :=
    (IsOpen.eventually_mem isOpen_ne hx).mono fun y hy => (hEuler y hy).symm
  have hEval : HasFDerivAt (fun y => fderiv ℝ f y y) (fderiv ℝ f x) x := by
    simpa [hHess] using hDf.hasFDerivAt.clm_apply (hasFDerivAt_id x)
  have hScale : fderiv ℝ f x = k • fderiv ℝ f x :=
    (hEval.congr_of_eventuallyEq hNear).unique (hf.hasFDerivAt.const_mul k)
  have hDeriv : fderiv ℝ f x = 0 := by
    have hmul : (1 - k) • fderiv ℝ f x = 0 := by rw [sub_smul, one_smul, ← hScale, sub_self]
    exact (smul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hk₁.symm)
  have hval := hEuler x hx
  rw [hDeriv, ContinuousLinearMap.zero_apply] at hval
  exact ⟨(mul_eq_zero.mp hval.symm).resolve_left hk₀, hDeriv⟩

/-- The exterior extension of a degree-`n` homogeneous function restricted to
the unit sphere. Its homogeneity degree is `-(n + 1)`. -/
def exteriorHomogeneousPotential (n : ℕ) (P : E → ℝ) (x : E) : ℝ :=
  ‖x‖ ^ (-(2 * (n : ℤ) + 1)) * P x

theorem exteriorHomogeneousPotential_smul (n : ℕ) {P : E → ℝ}
    (hP : ∀ (x : E) (t : ℝ), 0 < t → P (t • x) = t ^ n * P x)
    (x : E) {t : ℝ} (ht : 0 < t) :
    exteriorHomogeneousPotential n P (t • x) =
      t ^ (-((n : ℤ) + 1)) * exteriorHomogeneousPotential n P x := by
  unfold exteriorHomogeneousPotential
  rw [hP x t ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_zpow, ← zpow_natCast]
  rw [mul_assoc, mul_left_comm (‖x‖ ^ _), ← mul_assoc, ← zpow_add₀ ht.ne']
  congr 2
  omega

private theorem fderiv_fderiv_mul_eq_zero_of_zero_jet {f g : E → ℝ} {x : E} (hx : x ≠ 0)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 f y) (hg : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 g y)
    (hF₀ : f x = 0) (hF₁ : fderiv ℝ f x = 0) (hF₂ : fderiv ℝ (fderiv ℝ f) x = 0) :
    fderiv ℝ (fderiv ℝ (fun y => g y * f y)) x = 0 := by
  have hNum : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have h₁ : DifferentiableAt ℝ (fderiv ℝ f) x := ((hf x hx).fderiv_right hNum).differentiableAt le_rfl
  have h₂ : DifferentiableAt ℝ (fderiv ℝ g) x := ((hg x hx).fderiv_right hNum).differentiableAt le_rfl
  have h₃ := ((hg x hx).differentiableAt (by norm_num)).hasFDerivAt.fun_smul h₁.hasFDerivAt
  have h₄ := ((hf x hx).differentiableAt (by norm_num)).hasFDerivAt.fun_smul h₂.hasFDerivAt
  have hD : HasFDerivAt (𝕜 := ℝ) (fun y => g y • fderiv ℝ f y + f y • fderiv ℝ g y) 0 x := by
    convert h₃.add h₄ using 1
    ext y z
    simp [hF₀, hF₁, hF₂]
  have hNear : (fderiv ℝ (fun y => g y * f y)) =ᶠ[𝓝 x]
      (fun y => g y • fderiv ℝ f y + f y • fderiv ℝ g y) :=
    (IsOpen.eventually_mem isOpen_ne hx).mono fun y hy =>
      (((hg y hy).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
        ((hf y hy).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  exact (hD.congr_of_eventuallyEq hNear).fderiv

variable [InnerProductSpace ℝ E]

/-- At a nonzero Hessian-zero point of an exterior solid harmonic, the
homogeneous interior polynomial has vanishing derivative through order two. -/
theorem polynomial_zero_jet_of_exteriorHessian_zero (n : ℕ) {P : E → ℝ} {x : E}
    (hx : x ≠ 0)
    (hP : ∀ (y : E) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    (hSmooth : ∀ y, y ≠ 0 → ContDiffAt ℝ 2 P y)
    (hHess : fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential n P)) x = 0) :
    P x = 0 ∧ fderiv ℝ P x = 0 ∧ fderiv ℝ (fderiv ℝ P) x = 0 := by
  let f := exteriorHomogeneousPotential n P
  let g (y : E) := ‖y‖ ^ (2 * n + 1)
  have hg (y : E) (hy : y ≠ 0) : ContDiffAt ℝ 2 g y :=
    (contDiffAt_norm ℝ hy).pow _
  have hg₀ (y : E) (hy : y ≠ 0) : g y ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
  have hReciprocal (y : E) : ‖y‖ ^ (-(2 * (n : ℤ) + 1)) = (g y)⁻¹ := by
    unfold g
    rw [zpow_neg, ← zpow_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hf (y : E) (hy : y ≠ 0) : ContDiffAt ℝ 2 f y := by
    change ContDiffAt ℝ 2 (fun z => ‖z‖ ^ (-(2 * (n : ℤ) + 1)) * P z) y
    simp_rw [hReciprocal]
    exact ((hg y hy).inv (hg₀ y hy)).mul (hSmooth y hy)
  have hfD (y : E) (hy : y ≠ 0) := (hf y hy).differentiableAt (by norm_num)
  have hEuler (y : E) (hy : y ≠ 0) : fderiv ℝ f y y = ((-((n : ℤ) + 1) : ℤ) : ℝ) * f y :=
    euler_fderiv_of_zpow_homogeneous (hfD y hy) fun _ ht => exteriorHomogeneousPotential_smul n hP y ht
  have hNeg : (((-((n : ℤ) + 1) : ℤ) : ℝ)) < 0 := by
    push_cast
    exact neg_neg_of_pos (by positivity : 0 < (n : ℝ) + 1)
  have hFderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf x hx).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  obtain ⟨hF₀, hF₁⟩ := eq_zero_and_fderiv_eq_zero_of_euler_hessian_zero hx hNeg.ne
    (hNeg.trans zero_lt_one).ne hEuler (hfD x hx) hFderiv hHess
  have hReconstruct (y : E) (hy : y ≠ 0) : P y = g y * f y := by
    change P y = g y * (‖y‖ ^ (-(2 * (n : ℤ) + 1)) * P y)
    rw [hReciprocal, ← mul_assoc, mul_inv_cancel₀ (hg₀ y hy), one_mul]
  have hNear : P =ᶠ[𝓝 x] (fun y => g y * f y) := (IsOpen.eventually_mem isOpen_ne hx).mono hReconstruct
  refine ⟨by rw [hReconstruct x hx, hF₀, mul_zero], ?_, ?_⟩
  · rw [hNear.fderiv_eq, (((hg x hx).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      (hfD x hx).hasFDerivAt).fderiv, hF₀, hF₁, smul_zero, zero_smul, add_zero]
  · rw [(hNear.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact fderiv_fderiv_mul_eq_zero_of_zero_jet hx hf hg hF₀ hF₁ hHess

end Isomerization
