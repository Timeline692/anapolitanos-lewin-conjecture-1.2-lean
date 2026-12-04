import Isomerization.FiniteOverlapAmplitudeConvergence
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

/-- The exact spin amplitude regularized by an additional constant component. -/
def regularizedSpinAmplitude {n : ℕ} (δ : ℝ) (ψ : Spinor n) (x : Positions n) : ℝ :=
  √(δ ^ 2 + spinMassDensity ψ x)

private def augmentedSpinValues {n : ℕ} (δ : ℝ) (ψ : Spinor n) (x : Positions n) :
    EuclideanSpace ℂ (Option (Spins n)) :=
  WithLp.toLp 2 (fun i => i.elim (δ : ℂ) (fun s => ψ s x))

private theorem regularizedSpinAmplitude_eq_norm {n : ℕ} (δ : ℝ) (ψ : Spinor n) (x : Positions n) :
    regularizedSpinAmplitude δ ψ x = ‖augmentedSpinValues δ ψ x‖ := by
  have h : ‖augmentedSpinValues δ ψ x‖ ^ 2 = δ ^ 2 + spinMassDensity ψ x := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
    change ‖(δ : ℂ)‖ ^ 2 + ∑ s, ‖ψ s x‖ ^ 2 = δ ^ 2 + spinMassDensity ψ x
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, spinMassDensity]
  rw [regularizedSpinAmplitude, ← h, Real.sqrt_sq (norm_nonneg _)]

private theorem augmentedSpinValues_ne_zero {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    (ψ : Spinor n) (x : Positions n) : augmentedSpinValues δ ψ x ≠ 0 := by
  intro h
  have h₀ := congrArg (fun u : EuclideanSpace ℂ (Option (Spins n)) => u none) h
  change (δ : ℂ) = 0 at h₀
  exact hδ (Complex.ofReal_eq_zero.mp h₀)

private theorem contDiff_augmentedSpinValues {n : ℕ} (δ : ℝ) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s)) : ContDiff ℝ ∞ (augmentedSpinValues δ ψ) := by
  apply (contDiff_piLp 2).2
  rintro (_ | s)
  · exact contDiff_const
  · exact hψ s

theorem contDiff_regularizedSpinAmplitude {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    {ψ : Spinor n} (hψ : ∀ s, ContDiff ℝ ∞ (ψ s)) : ContDiff ℝ ∞ (regularizedSpinAmplitude δ ψ) := by
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Option (Spins n))) := InnerProductSpace.complexToReal
  have hEq : regularizedSpinAmplitude δ ψ = fun x => ‖augmentedSpinValues δ ψ x‖ :=
    funext (regularizedSpinAmplitude_eq_norm δ ψ)
  rw [hEq, contDiff_iff_contDiffAt]
  intro x
  exact (contDiffAt_norm ℝ (augmentedSpinValues_ne_zero hδ ψ x)).comp x
    (contDiff_augmentedSpinValues δ hψ).contDiffAt

theorem spinMassAmplitude_le_regularizedSpinAmplitude {n : ℕ} (δ : ℝ)
    (ψ : Spinor n) (x : Positions n) : spinMassAmplitude ψ x ≤ regularizedSpinAmplitude δ ψ x :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg δ))

/-- The exact regularized spin amplitude has no more squared directional
derivative than the sum of squares of the spinor directional derivatives. -/
theorem norm_fderiv_regularizedSpinAmplitude_sq_le {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0)
    {ψ : Spinor n} (hψ : ∀ s, ContDiff ℝ ∞ (ψ s)) (x v : Positions n) :
    ‖fderiv ℝ (regularizedSpinAmplitude δ ψ) x v‖ ^ 2 ≤
      ∑ s, ‖fderiv ℝ (ψ s) x v‖ ^ 2 := by
  let H := EuclideanSpace ℂ (Option (Spins n))
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let Z := augmentedSpinValues δ ψ
  have hZ := ((contDiff_augmentedSpinValues δ hψ).differentiable (by simp) x)
  have hNorm : DifferentiableAt ℝ (norm : H → ℝ) (Z x) :=
    (contDiffAt_norm ℝ (augmentedSpinValues_ne_zero hδ ψ x) : ContDiffAt ℝ 1 norm (Z x)).differentiableAt
      le_rfl
  have hNormBound : ‖fderiv ℝ (norm : H → ℝ) (Z x)‖ ≤ 1 :=
    by simpa only [NNReal.coe_one] using
      (norm_fderiv_le_of_lipschitz (f := (norm : H → ℝ)) (x₀ := Z x) ℝ lipschitzWith_one_norm)
  have hEq : regularizedSpinAmplitude δ ψ = (norm : H → ℝ) ∘ Z :=
    funext (regularizedSpinAmplitude_eq_norm δ ψ)
  have hEntry (i : Option (Spins n)) :
      (fderiv ℝ Z x v) i = fderiv ℝ (fun y => Z y i) x v := by
    let P : H →L[ℝ] ℂ := PiLp.proj 2 (fun _ : Option (Spins n) => ℂ) i
    exact (DFunLike.congr_fun (P.hasFDerivAt.comp x hZ.hasFDerivAt).fderiv v).symm
  have hEntry₀ : (fderiv ℝ Z x v) none = 0 := by
    rw [hEntry]
    change fderiv ℝ (Function.const (Positions n) (δ : ℂ)) x v = 0
    simp
  rw [hEq, fderiv_comp x hNorm hZ]
  calc
    ‖(fderiv ℝ (norm : H → ℝ) (Z x)).comp (fderiv ℝ Z x) v‖ ^ 2 ≤ ‖fderiv ℝ Z x v‖ ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
      exact ((fderiv ℝ (norm : H → ℝ) (Z x)).le_opNorm (fderiv ℝ Z x v)).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hNormBound (norm_nonneg _))
    _ = _ := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, hEntry₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_add]
      apply Finset.sum_congr rfl
      intro s _
      rw [hEntry]
      rfl

/-- The norm regularization converges to the exact spin amplitude if the
components converge almost everywhere and the regularization tends to zero. -/
theorem ae_tendsto_regularizedSpinAmplitude {n : ℕ} (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (ψ : ℕ → Spinor n) (ψ₀ : Spinor n)
    (hψ : ∀ s, ∀ᵐ x ∂volume, Tendsto (fun k => ψ k s x) atTop (𝓝 (ψ₀ s x))) :
    ∀ᵐ x ∂volume, Tendsto (fun k => regularizedSpinAmplitude (δ k) (ψ k) x) atTop
      (𝓝 (spinMassAmplitude ψ₀ x)) := by
  filter_upwards [(ae_all_iff).2 hψ] with x hx
  have hSum : Tendsto (fun k => spinMassDensity (ψ k) x) atTop (𝓝 (spinMassDensity ψ₀ x)) :=
    tendsto_finset_sum Finset.univ (fun s _ => (hx s).norm.pow 2)
  have h : Tendsto (fun k => δ k ^ 2 + spinMassDensity (ψ k) x) atTop (𝓝 (spinMassDensity ψ₀ x)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using (hδ.pow 2).add hSum
  exact (Real.continuous_sqrt.tendsto _).comp h

end Isomerization
