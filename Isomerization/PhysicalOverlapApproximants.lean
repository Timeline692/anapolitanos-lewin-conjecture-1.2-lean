import Isomerization.RegularizedSpinAmplitude
import Isomerization.SmoothFiniteOverlapMinimum

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

/-- Smooth compatible numerator and denominator amplitudes for the actual
finite overlap of a cutoff times the spin norm. In each approximate
quotient every translated numerator is controlled by the same cutoff
and regularized spin amplitude that define the denominator. -/
theorem exists_physicalOverlapApproximants {n : ℕ}
    (T : Finset (Positions n)) (hT : T.Nonempty) (θ : Positions n → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) (hδLim : Tendsto δ atTop (𝓝 0))
    (ψ : ℕ → Spinor n) (ψ₀ : Spinor n)
    (hψ : ∀ k t, ContDiff ℝ ∞ (ψ k t))
    (hψLim : ∀ t, ∀ᵐ x ∂volume, Tendsto (fun k => ψ k t x) atTop (𝓝 (ψ₀ t x))) :
    let b := fun k => regularizedSpinAmplitude (δ k) (ψ k)
    let a := fun k x => θ x * b k x
    let d₀ := finiteTranslateOverlap T hT (fun x => θ x * spinMassAmplitude ψ₀ x)
    ∃ d : ℕ → Positions n → ℝ,
      (∀ k, ContDiff ℝ ∞ (b k) ∧ ContDiff ℝ ∞ (d k) ∧ HasCompactSupport (d k)) ∧
      (∀ k x, 0 ≤ d k x) ∧
      (∀ k s, s ∈ T → ∀ x, d k (x - s) ≤ a k x ∧ a k x ≤ b k x) ∧
      (∀ k t x, ‖ψ k t x‖ ≤ b k x) ∧
      (∀ k x v, ‖fderiv ℝ (d k) x v‖ ≤ ∑ s ∈ T, ‖fderiv ℝ (a k) (x + s) v‖) ∧
      (∀ k x v, ‖fderiv ℝ (b k) x v‖ ^ 2 ≤ ∑ t, ‖fderiv ℝ (ψ k t) x v‖ ^ 2) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k => b k x) atTop (𝓝 (spinMassAmplitude ψ₀ x))) ∧
      (∀ᵐ x ∂volume, Tendsto (fun k => d k x) atTop (𝓝 (d₀ x))) := by
  intro b a d₀
  have hb : ∀ k, ContDiff ℝ ∞ (b k) := fun k =>
    contDiff_regularizedSpinAmplitude (hδ k).ne' (hψ k)
  have hb₀ (k : ℕ) (x : Positions n) : 0 ≤ b k x := Real.sqrt_nonneg _
  have ha (k : ℕ) : ContDiff ℝ ∞ (a k) := hθ.mul (hb k)
  have ha₀ (k : ℕ) (x : Positions n) : 0 ≤ a k x := mul_nonneg (hθ₀ x) (hb₀ k x)
  have hac (k : ℕ) : HasCompactSupport (a k) := hθc.mul_right
  choose d hd hdc hdval hdshift hdder using (fun k =>
    exists_smooth_finiteTranslateOverlap_approx T hT (a k) (ha k) (ha₀ k) (hac k) (hδ k))
  have hbLim : ∀ᵐ x ∂volume, Tendsto (fun k => b k x) atTop (𝓝 (spinMassAmplitude ψ₀ x)) :=
    ae_tendsto_regularizedSpinAmplitude δ hδLim ψ ψ₀ hψLim
  refine ⟨d, fun k => ⟨hb k, hd k, hdc k⟩, fun k x => (hdval k x).1,
    fun k s hs x => ⟨hdshift k s hs x, mul_le_of_le_one_left (hb₀ k x) (hθ₁ x)⟩,
    fun k t x => (norm_spinor_le_spinMassAmplitude (ψ k) t x).trans
      (spinMassAmplitude_le_regularizedSpinAmplitude (δ k) (ψ k) x),
    hdder, fun k => norm_fderiv_regularizedSpinAmplitude_sq_le (hδ k).ne' (hψ k), hbLim, ?_⟩
  have haLim : ∀ᵐ x ∂volume,
      Tendsto (fun k => a k x) atTop (𝓝 (θ x * spinMassAmplitude ψ₀ x)) :=
    hbLim.mono fun x hx => tendsto_const_nhds.mul hx
  filter_upwards [ae_tendsto_finiteTranslateOverlap T hT a _ haLim] with x hx
  have hError : Tendsto (fun k => ((T.card : ℝ) + 1) * δ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (T.card : ℝ) + 1)).mul hδLim
  have hLower : Tendsto
      (fun k => finiteTranslateOverlap T hT (a k) x - ((T.card : ℝ) + 1) * δ k)
      atTop (𝓝 (d₀ x)) := by simpa only [sub_zero] using hx.sub hError
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLower hx
    (fun k => sub_le_iff_le_add.mpr (hdval k x).2.2) (fun k => (hdval k x).2.1)

end Isomerization
