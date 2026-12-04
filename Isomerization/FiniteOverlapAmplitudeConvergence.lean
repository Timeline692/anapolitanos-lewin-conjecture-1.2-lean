import Isomerization.FiniteTranslateOverlap
import Isomerization.SeparatedEnergy

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

/-- The amplitude is the Euclidean norm across the spin components at a
fixed labelled nuclear configuration. -/
def spinMassAmplitude {n : ℕ} (ψ : Spinor n) (x : Positions n) : ℝ :=
  √(spinMassDensity ψ x)

theorem norm_spinor_le_spinMassAmplitude {n : ℕ} (ψ : Spinor n) (s : Spins n)
    (x : Positions n) : ‖ψ s x‖ ≤ spinMassAmplitude ψ x := by
  have h : ‖ψ s x‖ ^ 2 ≤ spinMassDensity ψ x :=
    Finset.single_le_sum (fun t _ => sq_nonneg ‖ψ t x‖) (Finset.mem_univ s)
  rw [spinMassAmplitude, ← Real.sqrt_sq (norm_nonneg (ψ s x))]
  exact Real.sqrt_le_sqrt h

theorem ae_tendsto_spinMassAmplitude {n : ℕ} (ψ : ℕ → Spinor n) (ψ₀ : Spinor n)
    (h : ∀ s, ∀ᵐ x ∂volume, Tendsto (fun k => ψ k s x) atTop (𝓝 (ψ₀ s x))) :
    ∀ᵐ x ∂volume, Tendsto (fun k => spinMassAmplitude (ψ k) x) atTop (𝓝 (spinMassAmplitude ψ₀ x)) := by
  filter_upwards [(ae_all_iff).2 h] with x hx
  have hSum : Tendsto (fun k => spinMassDensity (ψ k) x) atTop (𝓝 (spinMassDensity ψ₀ x)) :=
    tendsto_finset_sum Finset.univ (fun s _ => (hx s).norm.pow 2)
  exact (Real.continuous_sqrt.tendsto _).comp hSum

/-- A finite minimum of translated amplitudes preserves almost-everywhere
pointwise convergence. The translated null sets are controlled by
translation invariance of the product Lebesgue measure. -/
theorem ae_tendsto_finiteTranslateOverlap {n : ℕ} (T : Finset (Positions n)) (hT : T.Nonempty)
    (a : ℕ → Positions n → ℝ) (a₀ : Positions n → ℝ)
    (h : ∀ᵐ x ∂volume, Tendsto (fun k => a k x) atTop (𝓝 (a₀ x))) :
    ∀ᵐ x ∂volume, Tendsto (fun k => finiteTranslateOverlap T hT (a k) x) atTop
      (𝓝 (finiteTranslateOverlap T hT a₀ x)) := by
  have hShift (s : T) : ∀ᵐ x ∂volume, Tendsto (fun k => a k (x + s)) atTop (𝓝 (a₀ (x + s))) :=
    (measurePreserving_add_right volume (s : Positions n)).quasiMeasurePreserving.ae h
  filter_upwards [(ae_all_iff).2 hShift] with x hx
  let f (s : Positions n) : Option ℕ → ℝ := fun i =>
    Option.rec (a₀ (x + s)) (fun k => a k (x + s)) i
  have hInf : Tendsto (fun k => T.inf' hT f (some k)) atTop (𝓝 (T.inf' hT f none)) :=
    Finset.inf'_induction (p := fun g : Option ℕ → ℝ =>
      Tendsto (fun k => g (some k)) atTop (𝓝 (g none))) hT f
      (fun g hg j hj => hg.min hj) (fun s hs => hx ⟨s, hs⟩)
  simpa only [Finset.inf'_apply, finiteTranslateOverlap, f] using hInf

/-- Actual translated minima obey the pointwise order required in the
regularized overlap product rule. -/
theorem finiteTranslateOverlap_cutoffAmplitude_order {n : ℕ} (T : Finset (Positions n))
    (hT : T.Nonempty) (θ : Positions n → ℝ) (ψ : Spinor n)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1) {s : Positions n} (hs : s ∈ T)
    (t : Spins n) (x : Positions n) :
    let d := finiteTranslateOverlap T hT (fun y => θ y * spinMassAmplitude ψ y)
    0 ≤ d (x - s) ∧ d (x - s) ≤ spinMassAmplitude ψ x ∧ ‖ψ t x‖ ≤ spinMassAmplitude ψ x := by
  intro d
  have hd₀ : 0 ≤ d (x - s) :=
    Finset.le_inf' _ _ (fun _ _ => mul_nonneg (hθ₀ _) (Real.sqrt_nonneg _))
  have hda : d (x - s) ≤ θ x * spinMassAmplitude ψ x := by
    simpa only [sub_add_cancel] using
      Finset.inf'_le (fun z => θ (x - s + z) * spinMassAmplitude ψ (x - s + z)) hs
  exact ⟨hd₀, hda.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hθ₁ x)),
    norm_spinor_le_spinMassAmplitude ψ t x⟩

end Isomerization
