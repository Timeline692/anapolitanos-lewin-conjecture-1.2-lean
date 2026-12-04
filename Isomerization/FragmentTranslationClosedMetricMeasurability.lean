import Isomerization.FragmentTranslationClosedMetricDensity
import Isomerization.FragmentTranslationOperatorLogDet
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "End" => Spatial →L[ℝ] Spatial
local notation "axis" => EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3)

/-- For uniformly small spatial differentials, the actual inverse differential
is continuous in the reference electron position. -/
theorem continuous_fragmentTranslationInverseDifferential (r : ℝ) (c y : ι → Spatial)
    (hSmall : ∀ z, ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2) :
    Continuous (fun z : Spatial => Ring.inverse (fderiv ℝ (fragmentTranslationMap r c y) z)) := by
  let A := fderiv ℝ (fragmentTranslationMap r c y)
  have hA : Continuous A := (contDiff_fragmentTranslationMap r c y).continuous_fderiv (by simp)
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨u, hu⟩ := isUnit_of_half_close_to_one (hSmall z)
  have hInv : ContinuousAt (Ring.inverse : End → End) (A z) := by
    change (↑u : End) = A z at hu
    rw [← hu]
    exact (contDiffAt_ringInverse ℝ (n := 0) u).continuousAt
  exact hInv.comp hA.continuousAt

private theorem stronglyMeasurable_fragmentTranslationReferenceJet_apply (r : ℝ) (c y : ι → Spatial)
    (hSmall : ∀ z, ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (k : Fin 3) :
    StronglyMeasurable (fun x : Positions n => fragmentTranslationReferenceJet r c y u s i x k) := by
  have hDet (z : Spatial) : fragmentTranslationSingleJacobian r c y z ≠ 0 :=
    mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one (hSmall z)
  have hLog : ContDiff ℝ ∞ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) :=
    (contDiff_fragmentTranslationSingleJacobian r c y).log hDet
  have hCoeff : Continuous (fun x : Positions n => (1 / 2 : ℝ) *
      fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) (x i) (axis k 1)) :=
    continuous_const.mul (((hLog.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_apply i))
  exact (Lp.stronglyMeasurable (u.val (s, some (i, k)))).sub
    (hCoeff.stronglyMeasurable.smul (Lp.stronglyMeasurable (u.val (s, none))))

/-- The actual closed kinetic density is strongly measurable without any
transport hypotheses: its coefficients are continuous and its weak-jet
components have the canonical measurable L² representatives. -/
theorem stronglyMeasurable_fragmentTranslationClosedMetricDensity (r : ℝ) (c y : ι → Spatial)
    (hSmall : ∀ z, ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) :
    StronglyMeasurable (fragmentTranslationClosedMetricDensity r c y u s i) := by
  let Q (x : Positions n) := Ring.inverse (fderiv ℝ (fragmentTranslationMap r c y) (x i))
  let Z (x : Positions n) := fragmentTranslationReferenceJet r c y u s i x
  have hPoint (x : Positions n) : fragmentTranslationClosedMetricDensity r c y u s i x =
      ∑ j : Fin 3, ‖∑ k : Fin 3, (Q x (axis j 1)) k • Z x k‖ ^ 2 :=
    (sum_sq_transport_axes_eq_metric (Q x) (Z x)).symm
  rw [show fragmentTranslationClosedMetricDensity r c y u s i = _ from funext hPoint]
  have hQ : Continuous Q := (continuous_fragmentTranslationInverseDifferential r c y hSmall).comp (continuous_apply i)
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => (StronglyMeasurable.norm ?_).pow 2
  refine Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  have hM : Continuous (fun x => (Q x (axis j 1)) k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hQ.clm_apply continuous_const)
  exact hM.stronglyMeasurable.smul (stronglyMeasurable_fragmentTranslationReferenceJet_apply r c y hSmall u s i k)

theorem aestronglyMeasurable_fragmentTranslationClosedMetricDensity (r : ℝ) (c y : ι → Spatial)
    (hSmall : ∀ z, ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) :
    AEStronglyMeasurable (fragmentTranslationClosedMetricDensity r c y u s i) volume :=
  (stronglyMeasurable_fragmentTranslationClosedMetricDensity r c y hSmall u s i).aestronglyMeasurable

/-- A pointwise differentiable parameter family of measurable functions has
a measurable parameter derivative. Only an open neighbourhood with the
measurability and differentiability properties is needed. -/
theorem aestronglyMeasurable_deriv_of_open {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℝ → X → ℝ) (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t ∈ U)
    (hM : ∀ q ∈ U, AEStronglyMeasurable (f q) μ)
    (hD : ∀ x, DifferentiableOn ℝ (fun q => f q x) U) :
    AEStronglyMeasurable (fun x => deriv (fun q => f q x) t) μ := by
  classical
  let G (q : ℝ) (x : X) := if q ∈ U then (q - t)⁻¹ • (f q x - f t x) else 0
  have hG (q : ℝ) : AEStronglyMeasurable (G q) μ := by
    by_cases hq : q ∈ U
    · simpa only [G, hq, if_true] using ((hM q hq).sub (hM t ht)).const_smul ((q - t)⁻¹)
    · simpa only [G, hq, if_false] using (aestronglyMeasurable_const (b := (0 : ℝ)) (μ := μ))
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t) hG
  refine Eventually.of_forall fun x => ?_
  have hSlope := hasDerivAt_iff_tendsto_slope.mp ((hD x t ht).differentiableAt (hU.mem_nhds ht)).hasDerivAt
  apply hSlope.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ht)] with q hq
  dsimp only [G]
  rw [if_pos hq]
  rfl

/-- Both derivatives of a pointwise twice continuously differentiable real
parameter family are almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_deriv_and_deriv_deriv_of_open
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℝ → X → ℝ) (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t ∈ U)
    (hM : ∀ q ∈ U, AEStronglyMeasurable (f q) μ)
    (hD : ∀ x, ContDiffOn ℝ 2 (fun q => f q x) U) :
    AEStronglyMeasurable (fun x => deriv (fun q => f q x) t) μ ∧
      AEStronglyMeasurable (fun x => deriv (deriv (fun q => f q x)) t) μ := by
  have hFirst (q : ℝ) (hq : q ∈ U) : AEStronglyMeasurable (fun x => deriv (fun w => f w x) q) μ :=
    aestronglyMeasurable_deriv_of_open f U hU q hq hM (fun x => (hD x).differentiableOn (by norm_num))
  refine ⟨hFirst t ht, aestronglyMeasurable_deriv_of_open (fun q x => deriv (fun w => f w x) q)
    U hU t ht hFirst ?_⟩
  intro x
  exact ((hD x).deriv_of_isOpen (m := 1) hU (by norm_num)).differentiableOn le_rfl

/-- Measurability of both parameter derivatives of the actual closed metric
density on an open displacement interval. -/
theorem aestronglyMeasurable_fragmentTranslationClosedMetricDensity_parameter_derivatives
    (r : ℝ) (c y h : ι → Spatial) (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n)
    (U : Set ℝ) (hU : IsOpen U) (t : ℝ) (ht : t ∈ U)
    (hSmall : ∀ q ∈ U, ∀ z, ‖fderiv ℝ (fragmentTranslationMap r c (y + q • h)) z - (1 : End)‖ ≤ 1 / 2)
    (hD : ∀ x : Positions n, ContDiffOn ℝ 2
      (fun q => fragmentTranslationClosedMetricDensity r c (y + q • h) u s i x) U) :
    let F := fun q : ℝ => fragmentTranslationClosedMetricDensity r c (y + q • h) u s i
    AEStronglyMeasurable (fun x => deriv (fun q => F q x) t) volume ∧
      AEStronglyMeasurable (fun x => deriv (deriv (fun q => F q x)) t) volume :=
  aestronglyMeasurable_deriv_and_deriv_deriv_of_open _ U hU t ht
    (fun q hq => aestronglyMeasurable_fragmentTranslationClosedMetricDensity r c (y + q • h) (hSmall q hq) u s i) hD

end Isomerization
