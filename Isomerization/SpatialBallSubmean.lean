import Isomerization.SpatialHessianMatrix
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4500000 in
/-- Integration by parts converts the derivative of a weighted dilation
average into the trace of the spatial Hessian. -/
theorem integral_weighted_spatialDilation_derivative_eq_trace
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f) (c : Spatial) (t : ℝ)
    (ρ ψ : Spatial → ℝ) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψD : ∀ x, HasFDerivAt ψ ((-ρ x) • innerSL ℝ x) x) :
    (∫ x, ρ x * fderiv ℝ f (c + t • x) x) =
      t * ∫ x, ψ x * (spatialHessianMatrix f (c + t • x)).trace := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let s (x : Spatial) := c + t • x
  let g (i : Fin 3) (x : Spatial) := fderiv ℝ f (s x) (b i)
  let H (i : Fin 3) (x : Spatial) := fderiv ℝ (fderiv ℝ f) (s x) (b i) (b i)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hs : Continuous s := continuous_const.add (continuous_const.smul continuous_id)
  have hg (i : Fin 3) : Differentiable ℝ (g i) := by
    have hs' : Differentiable ℝ s := (differentiable_const c).add (differentiable_id.const_smul t)
    exact ((hdf.differentiable (by norm_num)).comp hs').clm_apply (differentiable_const (b i))
  have hH (i : Fin 3) : Continuous (H i) :=
    (((hdf.continuous_fderiv (by norm_num)).comp hs).clm_apply continuous_const).clm_apply
      continuous_const
  have hdg (i : Fin 3) (x : Spatial) : fderiv ℝ (g i) x (b i) = t * H i x := by
    have hs' : HasFDerivAt s (t • ContinuousLinearMap.id ℝ Spatial) x :=
      (hasFDerivAt_const c x).add ((hasFDerivAt_id x).const_smul t) |>.congr_fderiv (zero_add _)
    have h := (((hdf.differentiable (by norm_num) (s x)).hasFDerivAt.comp x hs').clm_apply
      (hasFDerivAt_const (b i) x))
    rw [show fderiv ℝ (g i) x = _ from h.fderiv]
    simp [H, ContinuousLinearMap.smul_apply]
  have hWeight (i : Fin 3) : Continuous (fun x => ρ x * ⟪x, b i⟫_ℝ * g i x) :=
    (hρ.mul (continuous_id.inner continuous_const)).mul ((hg i).continuous)
  have hI (i : Fin 3) : Integrable (fun x => ρ x * ⟪x, b i⟫_ℝ * g i x) :=
    (hWeight i).integrable_of_hasCompactSupport (hρc.mul_right.mul_right)
  have hJ (i : Fin 3) : Integrable (fun x => ψ x * H i x) :=
    (hψ.mul (hH i)).integrable_of_hasCompactSupport hψc.mul_right
  have hTerm (i : Fin 3) : (∫ x, ρ x * ⟪x, b i⟫_ℝ * g i x) = t * ∫ x, ψ x * H i x := by
    have hA : Integrable (fun x => fderiv ℝ ψ x (b i) * g i x) := by
      simp_rw [fun x => (hψD x).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
        innerSL_apply, neg_mul]
      exact (hI i).neg
    have hB : Integrable (fun x => ψ x * fderiv ℝ (g i) x (b i)) := by
      simp_rw [hdg, mul_left_comm (ψ _) t]
      exact (hJ i).const_mul t
    have hC := (hψ.mul (hg i).continuous).integrable_of_hasCompactSupport
      (μ := volume) hψc.mul_right
    have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hA hB hC
      (fun x => (hψD x).differentiableAt) (hg i)
    simp_rw [hdg, fun x => (hψD x).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply, neg_mul, integral_neg, neg_neg] at hIBP
    have hEq (x : Spatial) : ψ x * (t * H i x) = t * (ψ x * H i x) := mul_left_comm _ _ _
    simpa only [hEq, integral_const_mul] using hIBP.symm
  have hBasis (x : Spatial) : (∑ i, ⟪x, b i⟫_ℝ • b i) = x := by
    simpa only [b.repr_apply_apply, real_inner_comm] using b.sum_repr x
  have hExpand (x : Spatial) :
      ρ x * fderiv ℝ f (s x) x = ∑ i, ρ x * ⟪x, b i⟫_ℝ * g i x := by
    conv_lhs => arg 2; arg 2; rw [← hBasis x]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, g, mul_assoc]
  have hTrace (x : Spatial) : (spatialHessianMatrix f (s x)).trace = ∑ i, H i x := rfl
  change (∫ x, ρ x * fderiv ℝ f (s x) x) = t * ∫ x, ψ x * (spatialHessianMatrix f (s x)).trace
  simp_rw [hExpand]
  rw [integral_finset_sum _ (fun i _ => hI i)]
  simp_rw [hTerm]
  rw [← Finset.mul_sum]
  simp_rw [hTrace, Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => hJ i)]
  exact (Finset.mul_sum _ _ _).symm

set_option maxHeartbeats 4500000 in
/-- Differentiate a compactly supported weighted dilation average. -/
theorem hasDerivAt_spatialDilationAverage
    (f : Spatial → ℝ) (hf : ContDiff ℝ 1 f) (c : Spatial) (t : ℝ)
    (ρ : Spatial → ℝ) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρzero : ∀ x, 1 < ‖x‖ → ρ x = 0) :
    HasDerivAt (fun s : ℝ => ∫ x, ρ x * f (c + s • x))
      (∫ x, ρ x * fderiv ℝ f (c + t • x) x) t := by
  let K := Metric.closedBall (0 : Spatial) 1
  let F (s : ℝ) (x : Spatial) := ρ x * f (c + s • x)
  let G (p : ℝ × Spatial) := ρ p.2 * fderiv ℝ f (c + p.1 • p.2) p.2
  have hG : Continuous G := by
    have hAffine : Continuous (fun p : ℝ × Spatial => c + p.1 • p.2) :=
      continuous_const.add (continuous_fst.smul continuous_snd)
    exact (hρ.comp continuous_snd).mul
      (((hf.continuous_fderiv (by norm_num)).comp hAffine).clm_apply continuous_snd)
  have hFInt (s : ℝ) : Integrable (F s) :=
    (hρ.mul (hf.continuous.comp (continuous_const.add (continuous_const.smul continuous_id)))).integrable_of_hasCompactSupport
      hρc.mul_right
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ K) :=
    (isCompact_closedBall t 1).prod (isCompact_closedBall (0 : Spatial) 1)
  obtain ⟨B, hB⟩ := hK.bddAbove_image hG.norm.continuousOn
  let bound := K.indicator (fun _ : Spatial => B)
  have hIntBound : Integrable bound :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hbound (x : Spatial) (s : ℝ) (hs : s ∈ Metric.ball t 1) : ‖G (s, x)‖ ≤ bound x := by
    by_cases hx : x ∈ K
    · rw [show bound x = B from Set.indicator_of_mem hx _]
      exact hB (Set.mem_image_of_mem _ ⟨Metric.ball_subset_closedBall hs, hx⟩)
    · have hx' : 1 < ‖x‖ := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp [bound, hx, G, hρzero x hx']
  have hd (x : Spatial) (s : ℝ) : HasDerivAt (fun v => F v x) (G (s, x)) s := by
    have hAx : HasDerivAt (fun v : ℝ => c + v • x) x s := by
      simpa only [one_smul] using ((hasDerivAt_id s).smul_const x).const_add c
    exact (((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hAx).const_mul (ρ x))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (ε := 1)
    zero_lt_one (Eventually.of_forall fun s => (hFInt s).aestronglyMeasurable)
    (hFInt t) ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall hbound) hIntBound (Eventually.of_forall fun x s _ => hd x s)).2

set_option maxHeartbeats 4500000 in
/-- A nonnegative radial weight obtained from a compactly supported primitive
satisfies the centered submean inequality. -/
theorem spatial_weighted_submean
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f) (c : Spatial) (R : ℝ) (hR : 0 < R)
    (hTrace : ∀ x ∈ Metric.ball c R, 0 ≤ (spatialHessianMatrix f x).trace)
    (ρ ψ : Spatial → ℝ) (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρzero : ∀ x, 1 < ‖x‖ → ρ x = 0)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ₀ : ∀ x, 0 ≤ ψ x)
    (hψzero : ∀ x, 1 < ‖x‖ → ψ x = 0)
    (hψD : ∀ x, HasFDerivAt ψ ((-ρ x) • innerSL ℝ x) x) :
    (∫ x, ρ x) * f c ≤ ∫ x, ρ x * f (c + R • x) := by
  let F (t : ℝ) := ∫ x, ρ x * f (c + t • x)
  let G (t : ℝ) := t * ∫ x, ψ x * (spatialHessianMatrix f (c + t • x)).trace
  have hDeriv (t : ℝ) : HasDerivAt F (G t) t := by
    rw [show G t = _ from
      (integral_weighted_spatialDilation_derivative_eq_trace f hf c t ρ ψ hρ hρc hψ hψc hψD).symm]
    exact hasDerivAt_spatialDilationAverage f (hf.of_le (by norm_num)) c t ρ hρ hρc hρzero
  have hMono : MonotoneOn F (Icc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
      ((fun t => (hDeriv t).continuousAt) |> continuous_iff_continuousAt.mpr).continuousOn
      (fun t _ => (hDeriv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    refine mul_nonneg ht.1.le (integral_nonneg fun x => ?_)
    by_cases hx : 1 < ‖x‖
    · simp [hψzero x hx]
    · have hb : ‖t • x‖ ≤ t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_of_le_one_right ht.1.le (le_of_not_gt hx)
      have hMem : c + t • x ∈ Metric.ball c R := by
        simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hb.trans_lt ht.2
      exact mul_nonneg (hψ₀ x) (hTrace _ hMem)
  have h := hMono (show 0 ∈ Icc 0 R from ⟨le_rfl, hR.le⟩)
    (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩) hR.le
  simpa only [F, zero_smul, add_zero, integral_mul_const] using h

private def radialScalarWeight (k : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 (((k : ℝ) + 1) * (1 - s)))

private def radialWeight (k : ℕ) (x : Spatial) : ℝ := radialScalarWeight k (‖x‖ ^ 2)

private def radialPrimitive (k : ℕ) (x : Spatial) : ℝ :=
  (∫ s in ‖x‖ ^ 2..1, radialScalarWeight k s) / 2

private theorem continuous_radialScalarWeight (k : ℕ) : Continuous (radialScalarWeight k) := by
  unfold radialScalarWeight
  fun_prop

private theorem radialScalarWeight_eq_zero (k : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    radialScalarWeight k s = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs)))

private theorem radialWeight_eq_zero (k : ℕ) {x : Spatial} (hx : 1 ≤ ‖x‖) : radialWeight k x = 0 :=
  radialScalarWeight_eq_zero k (by nlinarith only [hx, sq_nonneg (‖x‖ - 1)])

private theorem radialPrimitive_eq_zero (k : ℕ) {x : Spatial} (hx : 1 ≤ ‖x‖) :
    radialPrimitive k x = 0 := by
  have hs : 1 ≤ ‖x‖ ^ 2 := by nlinarith only [hx, sq_nonneg (‖x‖ - 1)]
  have hInt : ∫ s in (1 : ℝ)..‖x‖ ^ 2, radialScalarWeight k s = ∫ s in (1 : ℝ)..‖x‖ ^ 2, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s h => radialScalarWeight_eq_zero k ((uIcc_of_le hs ▸ h).1)
  unfold radialPrimitive
  rw [intervalIntegral.integral_symm, hInt]
  simp

private theorem radialPrimitive_nonneg (k : ℕ) (x : Spatial) : 0 ≤ radialPrimitive k x := by
  by_cases hx : 1 ≤ ‖x‖
  · rw [radialPrimitive_eq_zero k hx]
  · exact div_nonneg (intervalIntegral.integral_nonneg_of_forall
      (pow_le_one₀ (norm_nonneg _) (le_of_not_ge hx)) (fun _ => le_max_left _ _)) (by norm_num)

private theorem hasFDerivAt_radialPrimitive (k : ℕ) (x : Spatial) :
    HasFDerivAt (radialPrimitive k) ((-radialWeight k x) • innerSL ℝ x) x := by
  have hC := continuous_radialScalarWeight k
  have hd := (intervalIntegral.integral_hasDerivAt_left (b := (1 : ℝ))
    (a := ‖x‖ ^ 2) (hC.intervalIntegrable _ _)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt).div_const 2
  have h := hd.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  convert h using 1
  ext v
  simp [radialWeight, ContinuousLinearMap.smul_apply, innerSL_apply]
  ring

private theorem radialWeight_le_one (k : ℕ) (x : Spatial) : radialWeight k x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem radialWeight_nonneg (k : ℕ) (x : Spatial) : 0 ≤ radialWeight k x :=
  le_max_left _ _

private theorem radialWeight_eventually_one (x : Spatial) (hx : ‖x‖ < 1) :
    ∀ᶠ k : ℕ in atTop, radialWeight k x = 1 := by
  have hw : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg _) hx (by decide : 2 ≠ 0))
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (1 - ‖x‖ ^ 2))
  filter_upwards [eventually_ge_atTop N] with k hk
  have hl : 1 ≤ ((k : ℝ) + 1) * (1 - ‖x‖ ^ 2) := by
    rw [← div_le_iff₀ hw]
    exact hN.trans ((by exact_mod_cast hk : (N : ℝ) ≤ k).trans (by linarith))
  simp only [radialWeight, radialScalarWeight, min_eq_left hl, max_eq_right zero_le_one]

private theorem continuous_radialWeight (k : ℕ) : Continuous (radialWeight k) :=
  (continuous_radialScalarWeight k).comp (continuous_norm.pow 2)

private theorem radialWeight_hasCompactSupport (k : ℕ) : HasCompactSupport (radialWeight k) := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : Spatial) 1) Metric.isClosed_closedBall ?_
  intro x hx
  apply radialWeight_eq_zero
  exact (show 1 < ‖x‖ by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx).le

private theorem radialPrimitive_hasCompactSupport (k : ℕ) : HasCompactSupport (radialPrimitive k) := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : Spatial) 1) Metric.isClosed_closedBall ?_
  intro x hx
  apply radialPrimitive_eq_zero
  exact (show 1 < ‖x‖ by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx).le

private theorem tendsto_integral_radialWeight_mul (g : Spatial → ℝ) (hg : Continuous g) :
    Tendsto (fun k => ∫ x, radialWeight k x * g x) atTop (𝓝 (∫ x in Metric.ball (0 : Spatial) 1, g x)) := by
  let K := Metric.closedBall (0 : Spatial) 1
  let U := Metric.ball (0 : Spatial) 1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Spatial) 1).bddAbove_image hg.norm.continuousOn
  let bound := K.indicator (fun _ : Spatial => B)
  have hIntBound : Integrable bound :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence bound
    (fun k => ((continuous_radialWeight k).mul hg).aestronglyMeasurable) hIntBound ?_ ?_
  · intro k
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [show bound x = B from Set.indicator_of_mem hx _]
      calc
        ‖radialWeight k x * g x‖ = radialWeight k x * ‖g x‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialWeight_nonneg k x)]
        _ ≤ ‖g x‖ := mul_le_of_le_one_left (norm_nonneg _) (radialWeight_le_one k x)
        _ ≤ B := hB (Set.mem_image_of_mem _ hx)
    · have hX : 1 < ‖x‖ := by
        simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp [bound, hx, radialWeight_eq_zero k hX.le]
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ U
    · have hX : ‖x‖ < 1 := by simpa only [U, Metric.mem_ball, dist_zero_right] using hx
      filter_upwards [radialWeight_eventually_one x hX] with k hk
      rw [show U.indicator g x = g x from Set.indicator_of_mem hx _, hk, one_mul]
    · have hX : 1 ≤ ‖x‖ := by simpa only [U, Metric.mem_ball, dist_zero_right, not_lt] using hx
      exact Eventually.of_forall fun k => by
        change U.indicator g x = radialWeight k x * g x
        rw [Set.indicator_of_notMem hx, radialWeight_eq_zero k hX, zero_mul]

private theorem spatial_unitBall_dilation_submean
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f) (c : Spatial) (R : ℝ) (hR : 0 < R)
    (hTrace : ∀ x ∈ Metric.ball c R, 0 ≤ (spatialHessianMatrix f x).trace) :
    (volume : Measure Spatial).real (Metric.ball 0 1) * f c ≤
      ∫ x in Metric.ball (0 : Spatial) 1, f (c + R • x) := by
  have h₁ : Tendsto (fun k => (∫ x, radialWeight k x) * f c) atTop
      (𝓝 ((volume : Measure Spatial).real (Metric.ball 0 1) * f c)) := by
    have h := (tendsto_integral_radialWeight_mul (fun _ => (1 : ℝ)) continuous_const).mul_const (f c)
    simpa only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using h
  have hc : Continuous (fun x : Spatial => f (c + R • x)) :=
    hf.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))
  refine le_of_tendsto_of_tendsto h₁ (tendsto_integral_radialWeight_mul _ hc) (Eventually.of_forall fun k => ?_)
  exact spatial_weighted_submean f hf c R hR hTrace (radialWeight k) (radialPrimitive k)
    (continuous_radialWeight k) (radialWeight_hasCompactSupport k)
    (fun _ hx => radialWeight_eq_zero k hx.le)
    (continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_radialPrimitive k x).continuousAt)
    (radialPrimitive_hasCompactSupport k) (radialPrimitive_nonneg k)
    (fun _ hx => radialPrimitive_eq_zero k hx.le) (hasFDerivAt_radialPrimitive k)

private theorem integral_spatial_ball_dilation (g : Spatial → ℝ) (c : Spatial) {R : ℝ} (hR : 0 < R) :
    (∫ x in Metric.ball (0 : Spatial) 1, g (c + R • x)) =
      (R ^ Module.finrank ℝ Spatial)⁻¹ * ∫ x in Metric.ball c R, g x := by
  let F := (Metric.ball c R).indicator g
  have hInd (x : Spatial) : (Metric.ball (0 : Spatial) 1).indicator (fun y => g (c + R • y)) x =
      F (c + R • x) := by
    have heq : c + R • x ∈ Metric.ball c R ↔ x ∈ Metric.ball (0 : Spatial) 1 := by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR, ← lt_div_iff₀' hR, div_self hR.ne']
    by_cases hx : x ∈ Metric.ball (0 : Spatial) 1
    · simp [F, hx, heq.mpr hx]
    · simp [F, hx, mt heq.mp hx]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [hInd]
  change (∫ x : Spatial, (fun y => F (c + y)) (R • x)) =
    (R ^ Module.finrank ℝ Spatial)⁻¹ * ∫ x in Metric.ball c R, g x
  calc
    _ = (R ^ Module.finrank ℝ Spatial)⁻¹ • (∫ x, F (c + x)) :=
      Measure.integral_comp_smul_of_nonneg (μ := volume) (fun y : Spatial => F (c + y)) R
        (hR := hR.le)
    _ = _ := by
      rw [smul_eq_mul, integral_add_left_eq_self]
      exact congrArg ((R ^ Module.finrank ℝ Spatial)⁻¹ * ·) (integral_indicator measurableSet_ball)

/-- A globally C² real function with nonnegative spatial Laplacian on the
open ball satisfies the centered ball submean inequality. -/
theorem spatial_ball_submean
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f) (c : Spatial) (R : ℝ) (hR : 0 < R)
    (hTrace : ∀ x ∈ Metric.ball c R, 0 ≤ (spatialHessianMatrix f x).trace) :
    (volume : Measure Spatial).real (Metric.ball c R) * f c ≤ ∫ x in Metric.ball c R, f x := by
  have h := spatial_unitBall_dilation_submean f hf c R hR hTrace
  have hScale := integral_spatial_ball_dilation (fun _ => (1 : ℝ)) c hR
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hScale
  rw [hScale, integral_spatial_ball_dilation f c hR, mul_assoc] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr (pow_pos hR _))

set_option maxHeartbeats 4000000 in
/-- The centered submean inequality is local. The function only needs to be
C² in an open neighborhood of the closed target ball. -/
theorem spatial_ball_submean_of_contDiffOn
    (f : Spatial → ℝ) {Ω : Set Spatial} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (c : Spatial) (R : ℝ) (hR : 0 < R) (hClosed : Metric.closedBall c R ⊆ Ω)
    (hTrace : ∀ x ∈ Metric.ball c R, 0 ≤ (spatialHessianMatrix f x).trace) :
    (volume : Measure Spatial).real (Metric.ball c R) * f c ≤ ∫ x in Metric.ball c R, f x := by
  obtain ⟨δ, hδ, hδΩ⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open hΩ hClosed
  rw [cthickening_closedBall hδ.le hR.le c] at hδΩ
  let B : ContDiffBump c := ⟨R, δ + R, hR, by linarith⟩
  let g (x : Spatial) := B x * f x
  have hg : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact B.contDiff.contDiffAt.mul ((hf x hx).contDiffAt (hΩ.mem_nhds hx))
    · have hOuter : x ∈ (Metric.closedBall c (δ + R))ᶜ := fun h => hx (hδΩ h)
      have hG : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hNear : ∀ᶠ y in 𝓝 x, y ∈ (Metric.closedBall c (δ + R))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds hOuter
        filter_upwards [hNear] with y hy
        have hy' : (δ + R) ≤ dist y c := le_of_lt (lt_of_not_ge (fun h => hy (Metric.mem_closedBall.mpr h)))
        change B y * f y = 0
        rw [B.zero_of_le_dist hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hG
  have hAgree : EqOn g f (Metric.closedBall c R) := by
    intro x hx
    change B x * f x = f x
    rw [B.one_of_mem_closedBall hx, one_mul]
  have hTrace' (x : Spatial) (hx : x ∈ Metric.ball c R) :
      0 ≤ (spatialHessianMatrix g x).trace := by
    have hNear : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball c R := Metric.isOpen_ball.mem_nhds hx
    have h : g =ᶠ[𝓝 x] f := hNear.mono fun y hy => hAgree (Metric.ball_subset_closedBall hy)
    have hEq : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) x := h.fderiv.fderiv_eq
    have hMatrix : spatialHessianMatrix g x = spatialHessianMatrix f x := by
      unfold spatialHessianMatrix
      rw [hEq]
    rw [hMatrix]
    exact hTrace x hx
  have hc := hAgree (Metric.mem_closedBall_self hR.le)
  have hInt : (∫ x in Metric.ball c R, g x) = ∫ x in Metric.ball c R, f x :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet (hAgree.mono Metric.ball_subset_closedBall)
  simpa only [hc, hInt] using spatial_ball_submean g hg c R hR hTrace'

end Isomerization
