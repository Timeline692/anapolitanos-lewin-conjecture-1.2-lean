import Isomerization.FragmentTranslationMetricVariation
import Isomerization.FragmentTranslationCutoffHessian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Function Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

local notation "End" => Spatial →L[ℝ] Spatial

private theorem hasDerivAt_affine_real_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) : HasDerivAt (fun s : ℝ => a + s • b) b t := by
  simpa only [one_smul] using ((hasDerivAt_id t).smul_const b).const_add a

set_option maxSynthPendingDepth 4 in
/-- First and second derivatives of a scalar differential evaluated along
affine paths in both its base point and its direction. -/
theorem scalar_jet_affine_line_deriv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (U : Set E) (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ g U)
    (a b e f : E) (ha : a ∈ U) :
    let D := fderiv ℝ g
    let Q := fderiv ℝ D
    let R := fderiv ℝ Q
    let P := fun t : ℝ => D (a + t • b) (e + t • f)
    |deriv P 0| ≤ ‖Q a‖ * ‖b‖ * ‖e‖ + ‖D a‖ * ‖f‖ ∧
    |deriv (deriv P) 0| ≤ ‖R a‖ * ‖b‖ ^ 2 * ‖e‖ + 2 * ‖Q a‖ * ‖b‖ * ‖f‖ := by
  let D := fderiv ℝ g
  let Q := fderiv ℝ D
  let R := fderiv ℝ Q
  let X (t : ℝ) := a + t • b
  let V (t : ℝ) := e + t • f
  let P (t : ℝ) := D (X t) (V t)
  let S (t : ℝ) := Q (X t) b (V t) + D (X t) f
  have hD (t : ℝ) (ht : X t ∈ U) :
      HasDerivAt (fun s => D (X s)) (Q (X t) b) t := by
    have hSmooth := (hG.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := ∞) (by simp)
    exact ((hSmooth.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_affine_real_line a b t)
  have hQ (t : ℝ) (ht : X t ∈ U) :
      HasDerivAt (fun s => Q (X s) b) (R (X t) b b) t := by
    have hSmooth := ((hG.contDiffAt (hU.mem_nhds ht)).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := ∞) (by simp)
    have hDeriv : HasDerivAt (fun s => Q (X s)) (R (X t) b) t :=
      ((hSmooth.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_affine_real_line a b t)
    simpa only [ContinuousLinearMap.map_zero, add_zero] using hDeriv.clm_apply (hasDerivAt_const t b)
  have hP (t : ℝ) (ht : X t ∈ U) : HasDerivAt P (S t) t :=
    (hD t ht).clm_apply (hasDerivAt_affine_real_line e f t)
  have hA : X 0 ∈ U := by simpa only [X, zero_smul, add_zero] using ha
  have hNear : ∀ᶠ t in 𝓝 0, X t ∈ U := by
    have hX : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
    exact hX.continuousAt.eventually (hU.mem_nhds hA)
  have hEq : deriv P =ᶠ[𝓝 0] S := hNear.mono fun t ht => (hP t ht).deriv
  have hSecond : HasDerivAt (deriv P)
      ((R (X 0) b b (V 0) + Q (X 0) b f) + Q (X 0) b f) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ hEq
    have hLast := (hD 0 hA).clm_apply (hasDerivAt_const 0 f)
    simpa only [ContinuousLinearMap.map_zero, add_zero] using
      ((hQ 0 hA).clm_apply (hasDerivAt_affine_real_line e f 0)).add hLast
  have h2 : |Q a b e| ≤ ‖Q a‖ * ‖b‖ * ‖e‖ :=
    ((Q a b).le_opNorm e).trans (mul_le_mul_of_nonneg_right ((Q a).le_opNorm b) (norm_nonneg _))
  have h2f : |Q a b f| ≤ ‖Q a‖ * ‖b‖ * ‖f‖ :=
    ((Q a b).le_opNorm f).trans (mul_le_mul_of_nonneg_right ((Q a).le_opNorm b) (norm_nonneg _))
  have h3 : |R a b b e| ≤ ‖R a‖ * ‖b‖ ^ 2 * ‖e‖ := by
    refine ((R a b b).le_opNorm e).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (((R a b).le_opNorm b).trans (mul_le_mul_of_nonneg_right ((R a).le_opNorm b) (norm_nonneg _))).trans_eq (by ring)
  change |deriv P 0| ≤ _ ∧ |deriv (deriv P) 0| ≤ _
  rw [(hP 0 hA).deriv, hSecond.deriv]
  simp only [S, X, V, zero_smul, add_zero]
  refine ⟨(abs_add_le _ _).trans (add_le_add h2 ((D a).le_opNorm f)), ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 h2f)) h2f).trans_eq (by ring))

end Isomerization
