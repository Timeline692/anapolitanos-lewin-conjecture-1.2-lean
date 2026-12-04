import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set MeasureTheory
open scoped Interval

noncomputable section
namespace Isomerization

/-- A smooth approximation from below to the positive part. Its derivative
changes monotonically from zero to one over the interval `[0, ε]`. -/
def smoothPositivePart (ε x : ℝ) : ℝ :=
  ∫ t in 0..x, Real.smoothTransition (t / ε)

private theorem contDiff_smoothPositivePartSlope (ε : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => Real.smoothTransition (t / ε)) :=
  Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

theorem hasDerivAt_smoothPositivePart (ε x : ℝ) :
    HasDerivAt (smoothPositivePart ε) (Real.smoothTransition (x / ε)) x := by
  have h := (contDiff_smoothPositivePartSlope ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem contDiff_smoothPositivePart (ε : ℝ) : ContDiff ℝ 2 (smoothPositivePart ε) := by
  change ContDiff ℝ (1 + 1) (smoothPositivePart ε)
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hasDerivAt_smoothPositivePart ε x).differentiableAt,
    by simp, ?_⟩
  have h : deriv (smoothPositivePart ε) = fun x => Real.smoothTransition (x / ε) :=
    funext fun x => (hasDerivAt_smoothPositivePart ε x).deriv
  rw [h]
  exact contDiff_smoothPositivePartSlope ε

theorem deriv_smoothPositivePart_nonneg (ε x : ℝ) : 0 ≤ deriv (smoothPositivePart ε) x := by
  rw [(hasDerivAt_smoothPositivePart ε x).deriv]
  exact Real.smoothTransition.nonneg _

theorem deriv_deriv_smoothPositivePart_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ deriv (deriv (smoothPositivePart ε)) x := by
  have h : deriv (smoothPositivePart ε) = fun t => Real.smoothTransition (t / ε) :=
    funext fun t => (hasDerivAt_smoothPositivePart ε t).deriv
  rw [h]
  exact (Real.smoothTransition.monotone.comp (fun _ _ hxy =>
    div_le_div_of_nonneg_right hxy hε.le)).deriv_nonneg

theorem smoothPositivePart_eq_zero_of_nonpos {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ 0) :
    smoothPositivePart ε x = 0 := by
  unfold smoothPositivePart
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · exact intervalIntegral.integral_zero
  · intro t ht
    rw [uIcc_of_ge hx] at ht
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht.2 hε.le)

/-- The smoothing differs from the positive part by at most the transition
width, uniformly on the whole real line. -/
theorem smoothPositivePart_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothPositivePart ε x ≤ max x 0 ∧ max x 0 ≤ smoothPositivePart ε x + ε := by
  by_cases hx : x ≤ 0
  · rw [smoothPositivePart_eq_zero_of_nonpos hε hx, max_eq_right hx, zero_add]
    exact ⟨le_rfl, hε.le⟩
  have hx₀ : 0 ≤ x := (lt_of_not_ge hx).le
  have hCont := (contDiff_smoothPositivePartSlope ε).continuous
  have hNonneg : 0 ≤ smoothPositivePart ε x :=
    intervalIntegral.integral_nonneg_of_forall hx₀ (fun _ => Real.smoothTransition.nonneg _)
  have hUpper : smoothPositivePart ε x ≤ x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hx₀ (hCont.intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x) (fun t _ => Real.smoothTransition.le_one (t / ε))
    simpa [smoothPositivePart] using h
  rw [max_eq_left hx₀]
  refine ⟨hUpper, ?_⟩
  by_cases hSmall : x ≤ ε
  · exact hSmall.trans (le_add_of_nonneg_left hNonneg)
  have hεx : ε ≤ x := le_of_lt (lt_of_not_ge hSmall)
  have hTail : (∫ t in ε..x, Real.smoothTransition (t / ε)) = x - ε := by
    calc
      _ = ∫ _ : ℝ in ε..x, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hεx] at ht
        exact Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr ht.1)
      _ = _ := by simp
  have hJoin := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hCont.intervalIntegrable 0 ε) (hCont.intervalIntegrable ε x)
  change smoothPositivePart ε ε + (∫ t in ε..x, Real.smoothTransition (t / ε)) =
    smoothPositivePart ε x at hJoin
  have hAt : 0 ≤ smoothPositivePart ε ε :=
    intervalIntegral.integral_nonneg_of_forall hε.le (fun _ => Real.smoothTransition.nonneg _)
  linarith only [hTail, hJoin, hAt]

end Isomerization
