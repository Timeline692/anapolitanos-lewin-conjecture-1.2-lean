import Isomerization.ExteriorBufferedTrialTrace
import Isomerization.SpatialBallSubmean
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

/-- A single translated Coulomb pole is smooth outside its pole. -/
theorem contDiffOn_invDistance_pole (p : Spatial) :
    ContDiffOn ℝ 2 (fun x => invDistance x p) ({p}ᶜ : Set Spatial) := by
  intro x hx
  have hxp : x - p ≠ 0 := sub_ne_zero.mpr hx
  have h : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖⁻¹) (x - p) :=
    (contDiffAt_norm ℝ hxp).inv (norm_ne_zero_iff.mpr hxp)
  simpa only [invDistance, dist_eq_norm] using
    (h.comp x (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt

/-- The actual inverse-distance kernel has zero spatial Hessian trace away
from its pole. -/
theorem trace_spatialHessianMatrix_invDistance_pole (p x : Spatial) (hx : x ≠ p) :
    (spatialHessianMatrix (fun y => invDistance y p) x).trace = 0 := by
  let f (x : Spatial) := ‖x‖⁻¹
  have hf : f = fun x : Spatial => ‖x‖ ^ (-1 : ℝ) := by
    funext y
    rw [Real.rpow_neg (norm_nonneg y), Real.rpow_one]
  have hGrad : fderiv ℝ (fun y => invDistance y p) = fun y => fderiv ℝ f (y + -p) := by
    funext y
    simp only [invDistance, dist_eq_norm, sub_eq_add_neg]
    change fderiv ℝ (fun y => f (y + -p)) y = fderiv ℝ f (y + -p)
    exact fderiv_comp_add_right (-p)
  have hMatrix : spatialHessianMatrix (fun y => invDistance y p) x =
      spatialHessianMatrix f (x - p) := by
    ext i j
    unfold spatialHessianMatrix
    rw [hGrad]
    have hDeriv : fderiv ℝ (fun y => fderiv ℝ f (y + -p)) x = fderiv ℝ (fderiv ℝ f) (x + -p) :=
      fderiv_comp_add_right (-p)
    rw [hDeriv, sub_eq_add_neg]
  rw [hMatrix, hf, trace_spatialHessianMatrix_norm_rpow (-1) (sub_ne_zero.mpr hx)]
  norm_num

private theorem trace_spatialHessianMatrix_neg_of_zero (f : Spatial → ℝ) (x : Spatial)
    (h : (spatialHessianMatrix f x).trace = 0) :
    (spatialHessianMatrix (fun y => - f y) x).trace = 0 := by
  have hGrad : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := by
    funext y
    exact fderiv_neg
  rw [show spatialHessianMatrix (fun y => -f y) x = - spatialHessianMatrix f x from by
    ext i j
    have hD : fderiv ℝ (fun y => -fderiv ℝ f y) x = -fderiv ℝ (fderiv ℝ f) x := fderiv_neg
    simp only [spatialHessianMatrix, hGrad, hD, Matrix.neg_apply,
      ContinuousLinearMap.neg_apply]]
  rw [Matrix.trace_neg, h, neg_zero]

/-- A ball disjoint from the Coulomb pole has the exact mean-value
identity. The identity holds at every finite positive radius inside the
punctured region. -/
theorem integral_ball_invDistance_eq (p c : Spatial) {R : ℝ}
    (hR : 0 < R) (hPole : R < dist c p) :
    (∫ x in ball c R, invDistance x p) = (volume : Measure Spatial).real (ball c R) * invDistance c p := by
  let f (x : Spatial) := invDistance x p
  let U : Set Spatial := {p}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hB : closedBall c R ⊆ U := by
    intro x hx
    change x ≠ p
    intro h
    subst x
    exact hPole.not_ge (by simpa only [dist_comm p c] using mem_closedBall.mp hx)
  have hTrace (x : Spatial) (hx : x ∈ ball c R) :
      (spatialHessianMatrix f x).trace = 0 :=
    trace_spatialHessianMatrix_invDistance_pole p x (hB (ball_subset_closedBall hx))
  have hPos := spatial_ball_submean_of_contDiffOn f hU (contDiffOn_invDistance_pole p) c R hR hB
    (fun x hx => (hTrace x hx).ge)
  have hNeg := spatial_ball_submean_of_contDiffOn (fun x => -f x) hU
    (contDiffOn_invDistance_pole p).neg c R hR hB
    (fun x hx => (trace_spatialHessianMatrix_neg_of_zero f x (hTrace x hx)).ge)
  rw [integral_neg, mul_neg] at hNeg
  exact le_antisymm (neg_le_neg_iff.mp hNeg) hPos

/-- An integrable weight on a parameter space may carry correlated
configurations. Its Coulomb poles inherit the mean identity whenever every
nonzero weight is uniformly separated from the target ball. -/
theorem integral_ball_weighted_poles_eq
    {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (pole : P → Spatial) (hpole : Measurable pole) (w : P → ℝ) (hw : Integrable w μ)
    (hwMeas : Measurable w) (c : Spatial) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hSupport : ∀ᵐ p ∂μ, w p ≠ 0 → R + ε ≤ dist c (pole p)) :
    IntegrableOn (fun x => ∫ p, w p * invDistance x (pole p) ∂μ) (ball c R) ∧
    (∫ x in ball c R, ∫ p, w p * invDistance x (pole p) ∂μ) =
      (volume : Measure Spatial).real (ball c R) * ∫ p, w p * invDistance c (pole p) ∂μ := by
  let ν : Measure Spatial := (volume : Measure Spatial).restrict (ball c R)
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let g (px : P × Spatial) := w px.1 * invDistance px.2 (pole px.1)
  have hg : Measurable g := hwMeas.comp measurable_fst |>.mul
    (measurable_snd.dist (hpole.comp measurable_fst)).inv
  have hd : Measurable fun px : P × Spatial => ‖w px.1‖ * ε⁻¹ :=
    ((hwMeas.comp measurable_fst).norm).mul measurable_const
  have hSet : MeasurableSet {px : P × Spatial | ‖g px‖ ≤ ‖w px.1‖ * ε⁻¹} :=
    measurableSet_le hg.norm hd
  have hBound : ∀ᵐ px ∂μ.prod ν, ‖g px‖ ≤ ‖w px.1‖ * ε⁻¹ := by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [hSupport] with p hp
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball c R))] with x hx
    by_cases hw0 : w p = 0
    · simp [g, hw0]
    have hTri := dist_triangle c x (pole p)
    have hxR : dist c x < R := by rw [dist_comm]; exact mem_ball.mp hx
    have hSep : ε ≤ dist x (pole p) := by linarith only [hTri, hxR, hp hw0]
    change ‖w p * (dist x (pole p))⁻¹‖ ≤ ‖w p‖ * ε⁻¹
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg)]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_div] using one_div_le_one_div_of_le hε hSep) (norm_nonneg _)
  have hMaj : Integrable (fun px : P × Spatial => ‖w px.1‖ * ε⁻¹) (μ.prod ν) :=
    (hw.norm.comp_fst ν).mul_const _
  have hInt : Integrable g (μ.prod ν) := hMaj.mono' hg.aestronglyMeasurable hBound
  refine ⟨hInt.integral_prod_right, ?_⟩
  have hMean : ∀ᵐ p ∂μ,
      (∫ x, w p * invDistance x (pole p) ∂ν) =
        (volume : Measure Spatial).real (ball c R) * (w p * invDistance c (pole p)) := by
    filter_upwards [hSupport] with p hp
    by_cases hw0 : w p = 0
    · simp [hw0]
    rw [integral_const_mul, integral_ball_invDistance_eq (pole p) c hR
      ((by linarith only [hε] : R < R + ε).trans_le (hp hw0))]
    ring
  calc
    _ = ∫ p, ∫ x, w p * invDistance x (pole p) ∂ν ∂μ := (integral_integral_swap hInt).symm
    _ = _ := by rw [integral_congr_ae hMean, integral_const_mul]

/-- Ball averaging commutes with taking the Coulomb potential of any finite
pole distribution uniformly separated from the ball. -/
theorem integral_ball_integral_invDistance_eq
    (μ : Measure Spatial) [IsFiniteMeasure μ] (c : Spatial) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hSupport : ∀ᵐ p ∂μ, R + ε ≤ dist c p) :
    (∫ x in ball c R, ∫ p, invDistance x p ∂μ) =
      (volume : Measure Spatial).real (ball c R) * ∫ p, invDistance c p ∂μ := by
  simpa only [id_eq, one_mul] using (integral_ball_weighted_poles_eq μ id measurable_id
    (fun _ => 1) (integrable_const 1) measurable_const c hR hε
    (hSupport.mono fun _ h _ => h)).2

end Isomerization
