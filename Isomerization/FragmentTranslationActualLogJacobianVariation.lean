import Isomerization.FragmentTranslationLogJetVariation
import Isomerization.FragmentTranslationOperatorLogDet

open Filter Function Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

local notation "End" => Spatial →L[ℝ] Spatial

variable {ι : Type*} [Fintype ι]

/-- The spatial derivative of the coordinate differential is affine in the
displacements, with linear part given by the actual cutoff Hessians. -/
theorem fderiv_fderiv_fragmentTranslationMap_on_displacement_line (r : ℝ) (c y h : ι → Spatial)
    (z v : Spatial) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c (y + t • h))) z v =
      fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z v +
        t • fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c h)) z v := by
  let L : (ι → Spatial) →L[ℝ] End := ∑ a,
    ((ContinuousLinearMap.smulRightL ℝ Spatial Spatial)
      (fderiv ℝ (fderiv ℝ (fragmentTranslationCutoff r (c a))) z v)).comp (ContinuousLinearMap.proj a)
  have hL (w : ι → Spatial) : fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c w)) z v = L w := by
    rw [fderiv_fderiv_fragmentTranslationMap_apply]
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    rfl
  rw [hL, hL, hL, map_add, map_smul]

/-- One component of the spatial logarithmic derivative of the actual
one-electron Jacobian, evaluated along a displacement line. -/
def fragmentTranslationLogJacobianSpatialJet (r : ℝ) (c y h : ι → Spatial) (z v : Spatial) (t : ℝ) : ℝ :=
  fderiv ℝ (fun x => Real.log ((fderiv ℝ (fragmentTranslationMap r c (y + t • h)) x).det)) z v

/-- No displacement derivative of the logarithmic Jacobian contributes on a
rigid fragment core, where the spatial logarithmic Jacobian is locally zero. -/
theorem fragmentTranslationLogJacobianSpatialJet_eq_zero_on_core (r : ℝ) (hr : 0 < r)
    (c y h : ι → Spatial) (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a : ι) (z v : Spatial) (hz : dist z (c a) < r / 8) (t : ℝ) :
    fragmentTranslationLogJacobianSpatialJet r c y h z v t = 0 := by
  have hLoc : (fun x => Real.log ((fderiv ℝ (fragmentTranslationMap r c (y + t • h)) x).det)) =ᶠ[𝓝 z]
      fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hz)] with w hw
    rw [fragmentTranslationMap_jacobian_eq_one_on_core r hr c (y + t • h) hsep a w (mem_ball.mp hw), Real.log_one]
  rw [fragmentTranslationLogJacobianSpatialJet, hLoc.fderiv_eq]
  simp

/-- Outside all closed cutoff balls the same spatial logarithmic Jacobian
vanishes for every displacement. -/
theorem fragmentTranslationLogJacobianSpatialJet_eq_zero_outside (r : ℝ) (hr : 0 < r)
    (c y h : ι → Spatial) (z v : Spatial) (hz : ∀ a, r / 4 < dist z (c a)) (t : ℝ) :
    fragmentTranslationLogJacobianSpatialJet r c y h z v t = 0 := by
  let U := ⋂ a : ι, {x : Spatial | r / 4 < dist x (c a)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hLoc : (fun x => Real.log ((fderiv ℝ (fragmentTranslationMap r c (y + t • h)) x).det)) =ᶠ[𝓝 z]
      fun _ => 0 := by
    filter_upwards [hU.mem_nhds (mem_iInter.mpr hz)] with w hw
    rw [fderiv_fragmentTranslationMap_eq_outside r hr c (y + t • h) w (mem_iInter.mp hw)]
    change Real.log (LinearMap.det (LinearMap.id : Spatial →ₗ[ℝ] Spatial)) = 0
    rw [LinearMap.det_id, Real.log_one]
  rw [fragmentTranslationLogJacobianSpatialJet, hLoc.fderiv_eq]
  simp

private theorem fragmentTranslationLogJacobianSpatialJet_eventually_eq (r : ℝ) (c y h : ι → Spatial)
    (z v : Spatial) (t₀ : ℝ) (U : Set End) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun T : End => Real.log T.det) U)
    (hA : fderiv ℝ (fragmentTranslationMap r c (y + t₀ • h)) z ∈ U) :
    let a := fderiv ℝ (fragmentTranslationMap r c y) z
    let b := fragmentTranslationDifferentialVariation r c z h
    let e := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z v
    let f := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c h)) z v
    fragmentTranslationLogJacobianSpatialJet r c y h z v =ᶠ[𝓝 t₀] fun t =>
      fderiv ℝ (fun T : End => Real.log T.det) (a + t • b) (e + t • f) := by
  intro a b e f
  have hLine : Continuous (fun t : ℝ => a + t • b) := continuous_const.add (continuous_id.smul continuous_const)
  have hAt : a + t₀ • b ∈ U := by
    rw [← fderiv_fragmentTranslationMap_on_displacement_line r c y h z t₀]
    exact hA
  have hNear : ∀ᶠ t in 𝓝 t₀, a + t • b ∈ U :=
    hLine.continuousAt.eventually (hU.mem_nhds hAt)
  filter_upwards [hNear] with t ht
  have hDiff : DifferentiableAt ℝ (fderiv ℝ (fragmentTranslationMap r c (y + t • h))) z :=
    ((contDiff_fragmentTranslationMap r c (y + t • h)).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hEval : fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z = a + t • b :=
    fderiv_fragmentTranslationMap_on_displacement_line r c y h z t
  have hG' : DifferentiableAt ℝ (fun T : End => Real.log T.det)
      (fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z) := by
    rw [hEval]
    exact (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
  unfold fragmentTranslationLogJacobianSpatialJet
  change fderiv ℝ ((fun T : End => Real.log T.det) ∘
    fderiv ℝ (fragmentTranslationMap r c (y + t • h))) z v = _
  rw [(hG'.hasFDerivAt.comp z hDiff.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hEval]
  exact congrArg (fderiv ℝ (fun T : End => Real.log T.det) (a + t • b))
    (fderiv_fderiv_fragmentTranslationMap_on_displacement_line r c y h z v t)

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 1200000 in
/-- Displacement derivatives of the actual spatial log-Jacobian component.
Once the first three scalar log-determinant jets are uniformly bounded on
the near-identity operator ball, the cutoff gives the inverse-square and
inverse-cube radius bounds with constants independent of all centres. -/
theorem exists_fragmentTranslationLogJacobian_parameter_deriv_bounds_of_operator_jet
    (U : Set End) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun T : End => Real.log T.det) U)
    (hMem : ∀ a : End, ‖a - 1‖ ≤ 1 / 2 → a ∈ U) {B : ℝ} (hB : 0 ≤ B)
    (hJet : ∀ a : End, ‖a - 1‖ ≤ 1 / 2 →
      let g := fun T : End => Real.log T.det
      ‖fderiv ℝ g a‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ g) a‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) a‖ ≤ B) :
    ∃ C H : ℝ, 0 < C ∧ 0 ≤ H ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (z v : Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      let L := fragmentTranslationLogJacobianSpatialJet r c y h z v
      |deriv L 0| ≤ (3 * B * H / (2 * r ^ 2)) * (∑ a, ‖h a‖) * ‖v‖ ∧
        |deriv (deriv L) 0| ≤ (5 * B * C * H / (2 * r ^ 3)) * (∑ a, ‖h a‖) ^ 2 * ‖v‖ := by
  obtain ⟨C, hC, hVariation⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  obtain ⟨H, hH, hHess⟩ := exists_fragmentTranslationMap_spatialHessian_norm_le (ι := ι)
  refine ⟨C, H, hC, hH, fun r hr c y h z v hy => ?_⟩
  let a := fderiv ℝ (fragmentTranslationMap r c y) z
  let b := fragmentTranslationDifferentialVariation r c z h
  let e := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z v
  let f := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c h)) z v
  let g := fun T : End => Real.log T.det
  let T := ∑ i, ‖h i‖
  let B₀ := C / r * T
  let E₀ := H / r ^ 2 * (r / (2 * C)) * ‖v‖
  let F₀ := H / r ^ 2 * T * ‖v‖
  have ha : ‖a - 1‖ ≤ 1 / 2 := by
    change ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2
    rw [← fragmentTranslationDifferentialVariation_apply]
    refine (hVariation r hr c y z).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    field_simp
  have hb : ‖b‖ ≤ B₀ := hVariation r hr c h z
  have he : ‖e‖ ≤ E₀ := by
    refine ((fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z).le_opNorm v).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((hHess r hr c y z).trans (mul_le_mul_of_nonneg_left hy (by positivity))) (norm_nonneg _)
  have hf : ‖f‖ ≤ F₀ :=
    ((fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c h)) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hHess r hr c h z) (norm_nonneg _))
  obtain ⟨h1, h2, h3⟩ := hJet a ha
  obtain ⟨hFirst, hSecond⟩ := scalar_jet_affine_line_deriv_bounds g U hU hG a b e f (hMem a ha)
  have hInit : fderiv ℝ (fragmentTranslationMap r c (y + (0 : ℝ) • h)) z ∈ U := by
    simpa only [zero_smul, add_zero] using hMem a ha
  have hEq := fragmentTranslationLogJacobianSpatialJet_eventually_eq r c y h z v 0 U hU hG hInit
  dsimp only
  rw [hEq.deriv_eq, hEq.deriv.deriv_eq]
  constructor
  · refine hFirst.trans ?_
    calc
      _ ≤ B * B₀ * E₀ + B * F₀ := by
        have hBB : ‖fderiv ℝ (fderiv ℝ g) a‖ * ‖b‖ ≤ B * B₀ :=
          mul_le_mul h2 hb (norm_nonneg _) hB
        exact add_le_add (mul_le_mul hBB he (norm_nonneg _) (mul_nonneg hB ((norm_nonneg _).trans hb)))
          (mul_le_mul h1 hf (norm_nonneg _) hB)
      _ = _ := by
        dsimp only [B₀, E₀, F₀, T]
        field_simp
        ring
  · refine hSecond.trans ?_
    calc
      _ ≤ B * B₀ ^ 2 * E₀ + 2 * B * B₀ * F₀ := by
        have hBB : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) a‖ * ‖b‖ ^ 2 ≤ B * B₀ ^ 2 :=
          mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) hB
        have hQB : 2 * ‖fderiv ℝ (fderiv ℝ g) a‖ * ‖b‖ ≤ 2 * B * B₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hb (norm_nonneg _) (by positivity)
        exact add_le_add (mul_le_mul hBB he (norm_nonneg _) (by positivity))
          (mul_le_mul hQB hf (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hb)))
      _ = _ := by
        dsimp only [B₀, E₀, F₀, T]
        field_simp
        ring

set_option maxSynthPendingDepth 4 in
/-- Uniform first and second displacement bounds for the logarithmic gradient
of the actual fragment Jacobian, tested against an arbitrary spatial vector.
The constants are independent of the fragment centres and reference point. -/
theorem exists_fragmentTranslationLogJacobian_parameter_deriv_bounds :
    ∃ C L₁ L₂ : ℝ, 0 < C ∧ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      ∀ r > 0, ∀ (c y h : ι → Spatial) (z v : Spatial),
        (∑ a, ‖y a‖) ≤ r / (2 * C) →
        let L := fragmentTranslationLogJacobianSpatialJet r c y h z v
        |deriv L 0| ≤ L₁ / r ^ 2 * (∑ a, ‖h a‖) * ‖v‖ ∧
          |deriv (deriv L) 0| ≤ L₂ / r ^ 3 * (∑ a, ‖h a‖) ^ 2 * ‖v‖ := by
  obtain ⟨B, hB, hJet⟩ := exists_fragmentTranslationOperatorLogDet_jet_bound
  obtain ⟨C, H, hC, hH, hBound⟩ :=
    exists_fragmentTranslationLogJacobian_parameter_deriv_bounds_of_operator_jet (ι := ι)
      fragmentTranslationOperatorLogDetDomain isOpen_fragmentTranslationOperatorLogDetDomain
      contDiffOn_fragmentTranslationOperatorLogDet
      (fun _ => mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one) hB hJet
  refine ⟨C, 3 * B * H / 2, 5 * B * C * H / 2, hC, by positivity, by positivity, ?_⟩
  intro r hr c y h z v hy
  simpa only [div_div] using hBound r hr c y h z v hy

/-- The actual spatial logarithmic Jacobian component is smooth in the line
parameter at every displacement with near-identity spatial differential. -/
theorem contDiffAt_fragmentTranslationLogJacobianSpatialJet (r : ℝ) (c y h : ι → Spatial)
    (z v : Spatial) (t₀ : ℝ)
    (hA : ‖fderiv ℝ (fragmentTranslationMap r c (y + t₀ • h)) z - (1 : End)‖ ≤ 1 / 2) :
    ContDiffAt ℝ ∞ (fragmentTranslationLogJacobianSpatialJet r c y h z v) t₀ := by
  let U := fragmentTranslationOperatorLogDetDomain
  let g := fragmentTranslationOperatorLogDet
  let a := fderiv ℝ (fragmentTranslationMap r c y) z
  let b := fragmentTranslationDifferentialVariation r c z h
  let e := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c y)) z v
  let f := fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c h)) z v
  have hA' : fderiv ℝ (fragmentTranslationMap r c (y + t₀ • h)) z ∈ U :=
    mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one hA
  have hAt : a + t₀ • b ∈ U := by
    rw [← fderiv_fragmentTranslationMap_on_displacement_line r c y h z t₀]
    exact hA'
  have hG := contDiffOn_fragmentTranslationOperatorLogDet.contDiffAt
    (isOpen_fragmentTranslationOperatorLogDetDomain.mem_nhds hAt)
  have hLeft : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ g (a + t • b)) t₀ :=
    (hG.fderiv_right (m := ∞) (by simp)).comp t₀ (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hRight : ContDiffAt ℝ ∞ (fun t : ℝ => e + t • f) t₀ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hEq := fragmentTranslationLogJacobianSpatialJet_eventually_eq r c y h z v t₀ U
    isOpen_fragmentTranslationOperatorLogDetDomain contDiffOn_fragmentTranslationOperatorLogDet hA'
  exact (hLeft.clm_apply hRight).congr_of_eventuallyEq hEq

set_option maxSynthPendingDepth 4 in
/-- The undifferentiated logarithmic gradient is of order the displacement
size times `r⁻²`, and is smooth along the displacement line in this regime. -/
theorem exists_fragmentTranslationLogJacobian_parameter_smooth_value_bound :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 ≤ L₀ ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (z v : Spatial) (t₀ : ℝ),
      (∑ a, ‖y a + t₀ • h a‖) ≤ r / (2 * C) →
      ContDiffAt ℝ ∞ (fragmentTranslationLogJacobianSpatialJet r c y h z v) t₀ ∧
        |fragmentTranslationLogJacobianSpatialJet r c y h z v t₀| ≤
          L₀ / r ^ 2 * (∑ a, ‖y a + t₀ • h a‖) * ‖v‖ := by
  obtain ⟨C, hC, hVar⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  obtain ⟨H, hH, hHess⟩ := exists_fragmentTranslationMap_spatialHessian_norm_le (ι := ι)
  obtain ⟨B, hB, hJet⟩ := exists_fragmentTranslationOperatorLogDet_jet_bound
  refine ⟨C, B * H, hC, mul_nonneg hB hH, fun r hr c y h z v t₀ hy => ?_⟩
  let w : ι → Spatial := y + t₀ • h
  have ha : ‖fderiv ℝ (fragmentTranslationMap r c w) z - (1 : End)‖ ≤ 1 / 2 := by
    rw [← fragmentTranslationDifferentialVariation_apply]
    refine (hVar r hr c w z).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    field_simp
  refine ⟨contDiffAt_fragmentTranslationLogJacobianSpatialJet r c y h z v t₀ ha, ?_⟩
  have hEval := (fragmentTranslationLogJacobianSpatialJet_eventually_eq r c y h z v t₀
    fragmentTranslationOperatorLogDetDomain isOpen_fragmentTranslationOperatorLogDetDomain
    contDiffOn_fragmentTranslationOperatorLogDet (mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one ha)).eq_of_nhds
  rw [hEval, ← fderiv_fragmentTranslationMap_on_displacement_line,
    ← fderiv_fderiv_fragmentTranslationMap_on_displacement_line]
  have h1 := (hJet _ ha).1
  have h2 : ‖fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c w)) z v‖ ≤ (H / r ^ 2 * ∑ a, ‖w a‖) * ‖v‖ :=
    ((fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c w)) z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hHess r hr c w z) (norm_nonneg _))
  refine ((fderiv ℝ fragmentTranslationOperatorLogDet (fderiv ℝ (fragmentTranslationMap r c w) z)).le_opNorm
    (fderiv ℝ (fderiv ℝ (fragmentTranslationMap r c w)) z v)).trans ?_
  refine (mul_le_mul h1 h2 (norm_nonneg _) hB).trans_eq ?_
  simp only [w, Pi.add_apply, Pi.smul_apply]
  ring

end Isomerization
