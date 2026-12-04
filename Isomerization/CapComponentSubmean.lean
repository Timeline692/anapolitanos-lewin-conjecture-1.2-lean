import Isomerization.CapComponentCutoff
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set Metric MeasureTheory

noncomputable section
namespace Isomerization

/-- The smooth submean inequality passes to the component cutoff by
one-sided uniform approximation. The ball is allowed to cross the
boundary of the physical component. -/
theorem capComponentPositivePart_ball_submean_of_smooth
    {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {O : Set Spatial} (hO : IsOpen O) {realize : Spatial → X} (hRealize : ContinuousOn realize O)
    {U : Set X} (hU : IsOpen U) (a : X) {g : Spatial → ℝ} (hG : ContDiffOn ℝ 2 g O)
    (hOutside : ∀ y ∈ O, realize y ∉ U → g y < 0)
    (hTrace : ∀ y ∈ O, 0 ≤ (spatialHessianMatrix g y).trace)
    (μ : Measure Spatial) [IsFiniteMeasureOnCompacts μ] {c : Spatial} {ρ : ℝ}
    (hBall : closedBall c ρ ⊆ O)
    (hMean : ∀ f : Spatial → ℝ, ContDiffOn ℝ 2 f O →
      (∀ x ∈ O, 0 ≤ (spatialHessianMatrix f x).trace) →
      μ.real (ball c ρ) * f c ≤ ∫ y in ball c ρ, f y ∂μ) :
    let u := capComponentCutoff O realize U a (fun t => max t 0) g
    IntegrableOn u (ball c ρ) μ ∧ μ.real (ball c ρ) * u c ≤ ∫ y in ball c ρ, u y ∂μ := by
  let u := capComponentCutoff O realize U a (fun t => max t 0) g
  have hUcont : ContinuousOn u O :=
    continuousOn_capComponentPositivePart hO hRealize hU a hG.continuousOn hOutside
  have hInt (f : Spatial → ℝ) (hf : ContinuousOn f O) : IntegrableOn f (ball c ρ) μ :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall c ρ) (hf.mono hBall)).mono_set
      ball_subset_closedBall
  have huInt := hInt u hUcont
  refine ⟨huInt, le_of_forall_pos_le_add fun t ht => ?_⟩
  let m := μ.real (ball c ρ)
  have hm : 0 ≤ m := measureReal_nonneg
  let ε := t / (m + 1)
  have hmp : 0 < m + 1 := by linarith
  have hε : 0 < ε := div_pos ht hmp
  have hError : m * ε ≤ t := by
    change m * (t / (m + 1)) ≤ t
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hmp).mpr (by nlinarith only [ht])
  let w := capComponentCutoff O realize U a (smoothPositivePart ε) g
  have hSmooth := smoothPositiveComponentCutoff_contDiffOn_and_trace_nonneg
    hO hRealize hU a hG hOutside hTrace hε
  have hwInt := hInt w hSmooth.1.continuousOn
  have hPoint (y : Spatial) : w y ≤ u y ∧ u y ≤ w y + ε := by
    by_cases hy : y ∈ O ∩ realize ⁻¹' pathComponentIn U a
    · simpa only [w, u, capComponentCutoff, indicator_of_mem hy, Function.comp_apply] using
        smoothPositivePart_bounds hε (g y)
    · simp only [w, u, capComponentCutoff, indicator_of_notMem hy, zero_add]
      exact ⟨le_rfl, hε.le⟩
  have hIntegral : (∫ y in ball c ρ, w y ∂μ) ≤ ∫ y in ball c ρ, u y ∂μ :=
    setIntegral_mono_on hwInt huInt measurableSet_ball (fun y _ => (hPoint y).1)
  calc
    m * u c ≤ m * (w c + ε) := mul_le_mul_of_nonneg_left (hPoint c).2 hm
    _ = m * w c + m * ε := mul_add _ _ _
    _ ≤ (∫ y in ball c ρ, w y ∂μ) + m * ε :=
      add_le_add_right (hMean w hSmooth.1 hSmooth.2) _
    _ ≤ (∫ y in ball c ρ, u y ∂μ) + t := add_le_add hIntegral hError

end Isomerization
