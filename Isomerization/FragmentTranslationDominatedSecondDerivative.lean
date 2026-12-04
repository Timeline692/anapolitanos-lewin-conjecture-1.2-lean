import Isomerization.FragmentTranslationCoulombDifferentiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Isomerization

private theorem contDiffAt_deriv_succ_real {m : WithTop ℕ∞} {f : ℝ → ℝ} {t : ℝ}
    (h : ContDiffAt ℝ (m + 1) f t) : ContDiffAt ℝ m (deriv f) t := by
  simpa only [fderiv_deriv] using h.fderiv_right_succ.clm_apply (contDiffAt_const (c := (1 : ℝ)))

/-- Two identified parameter derivatives pass through an integral under a
single integrable majorant for the integrand and both derivatives. -/
theorem hasDerivAt_integral_twice_on_open
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℝ} (hU : IsOpen U) {F F₁ F₂ : ℝ → X → ℝ} {W : X → ℝ}
    (hMeas : ∀ s ∈ U, AEStronglyMeasurable (F s) μ ∧
      AEStronglyMeasurable (F₁ s) μ ∧ AEStronglyMeasurable (F₂ s) μ)
    (hW : Integrable W μ)
    (hBound : ∀ x s, s ∈ U → ‖F s x‖ ≤ W x ∧ ‖F₁ s x‖ ≤ W x ∧ ‖F₂ s x‖ ≤ W x)
    (hDeriv : ∀ x s, s ∈ U → HasDerivAt (fun v => F v x) (F₁ s x) s ∧
      HasDerivAt (fun v => F₁ v x) (F₂ s x) s)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F₁ t x ∂μ) t ∧
      HasDerivAt (deriv (fun s => ∫ x, F s x ∂μ)) (∫ x, F₂ t x ∂μ) t := by
  have hFirst (s : ℝ) (hs : s ∈ U) :
      HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, F₁ s x ∂μ) s :=
    hasDerivAt_integral_on_open hU hs (fun r hr => (hMeas r hr).1)
      (hW.mono' (hMeas s hs).1 (Eventually.of_forall fun x => (hBound x s hs).1))
      (hMeas s hs).2.1 hW (fun x r hr => (hBound x r hr).2.1) (fun x r hr => (hDeriv x r hr).1)
  have hSecond : HasDerivAt (fun s => ∫ x, F₁ s x ∂μ) (∫ x, F₂ t x ∂μ) t :=
    hasDerivAt_integral_on_open hU ht (fun s hs => (hMeas s hs).2.1)
      (hW.mono' (hMeas t ht).2.1 (Eventually.of_forall fun x => (hBound x t ht).2.1))
      (hMeas t ht).2.2 hW (fun x s hs => (hBound x s hs).2.2) (fun x s hs => (hDeriv x s hs).2)
  refine ⟨hFirst t ht, hSecond.congr_of_eventuallyEq ?_⟩
  filter_upwards [hU.mem_nhds ht] with s hs
  exact (hFirst s hs).deriv

/-- Twice differentiate an integral of pointwise (C^2) parameter
sections, with a common integrable bound on their three jets. -/
theorem hasDerivAt_integral_twice_on_open_of_contDiff
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℝ} (hU : IsOpen U) (F : ℝ → X → ℝ) {W : X → ℝ}
    (hC : ∀ x s, s ∈ U → ContDiffAt ℝ 2 (fun v => F v x) s)
    (hW : Integrable W μ) :
    let F₁ (s : ℝ) (x : X) := deriv (fun v => F v x) s
    let F₂ (s : ℝ) (x : X) := deriv (deriv (fun v => F v x)) s
    (∀ s ∈ U, AEStronglyMeasurable (F s) μ ∧
      AEStronglyMeasurable (F₁ s) μ ∧ AEStronglyMeasurable (F₂ s) μ) →
    (∀ x s, s ∈ U → ‖F s x‖ ≤ W x ∧ ‖F₁ s x‖ ≤ W x ∧ ‖F₂ s x‖ ≤ W x) →
    ∀ t ∈ U, HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F₁ t x ∂μ) t ∧
      HasDerivAt (deriv (fun s => ∫ x, F s x ∂μ)) (∫ x, F₂ t x ∂μ) t := by
  intro F₁ F₂ hMeas hBound t ht
  refine hasDerivAt_integral_twice_on_open hU hMeas hW hBound (fun x s hs => ?_) ht
  have h₁ : ContDiffAt ℝ 1 (deriv (fun v => F v x)) s :=
    contDiffAt_deriv_succ_real (m := 1) (hC x s hs)
  exact ⟨((hC x s hs).differentiableAt (by norm_num)).hasDerivAt,
    (h₁.differentiableAt le_rfl).hasDerivAt⟩

/-- Pointwise (C^2) parameter sections with one integrable bound on the
three jets give a (C^2) integral on the open parameter domain. -/
theorem contDiffOn_integral_two_of_dominated
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℝ} (hU : IsOpen U) (F : ℝ → X → ℝ) {W : X → ℝ}
    (hC : ∀ x s, s ∈ U → ContDiffAt ℝ 2 (fun v => F v x) s)
    (hW : Integrable W μ) :
    let F₁ (s : ℝ) (x : X) := deriv (fun v => F v x) s
    let F₂ (s : ℝ) (x : X) := deriv (deriv (fun v => F v x)) s
    (∀ s ∈ U, AEStronglyMeasurable (F s) μ ∧
      AEStronglyMeasurable (F₁ s) μ ∧ AEStronglyMeasurable (F₂ s) μ) →
    (∀ x s, s ∈ U → ‖F s x‖ ≤ W x ∧ ‖F₁ s x‖ ≤ W x ∧ ‖F₂ s x‖ ≤ W x) →
    ContDiffOn ℝ 2 (fun s => ∫ x, F s x ∂μ) U := by
  intro F₁ F₂ hMeas hBound
  have hD := hasDerivAt_integral_twice_on_open_of_contDiff hU F hC hW hMeas hBound
  have hSecondCont : ContinuousOn (fun s => ∫ x, F₂ s x ∂μ) U := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hNear : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds ht
    refine tendsto_integral_filter_of_dominated_convergence W
      (hNear.mono fun s hs => (hMeas s hs).2.2)
      (hNear.mono fun s hs => Eventually.of_forall fun x => (hBound x s hs).2.2) hW ?_
    refine Eventually.of_forall fun x => ?_
    have h₁ := contDiffAt_deriv_succ_real (m := 1) (hC x t ht)
    exact (contDiffAt_deriv_succ_real (m := 0) h₁).continuousAt
  change ContDiffOn ℝ (1 + 1) (fun s => ∫ x, F s x ∂μ) U
  refine (contDiffOn_succ_iff_deriv_of_isOpen hU).2
    ⟨fun t ht => (hD t ht).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  change ContDiffOn ℝ (0 + 1) (deriv (fun s => ∫ x, F s x ∂μ)) U
  refine (contDiffOn_succ_iff_deriv_of_isOpen hU).2
    ⟨fun t ht => (hD t ht).2.differentiableAt.differentiableWithinAt, by simp, contDiffOn_zero.2 ?_⟩
  exact hSecondCont.congr (fun t ht => (hD t ht).2.deriv)

end Isomerization
