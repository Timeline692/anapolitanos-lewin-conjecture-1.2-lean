import Isomerization.Coulomb
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-- The homogeneous quadratic of one rank-one charge moment. -/
def rankOneQuadrupolePolynomial (a x : Spatial) : ℝ :=
  (3 * ⟪a, x⟫_ℝ ^ 2 - ‖a‖ ^ 2 * ‖x‖ ^ 2) / 2

theorem contDiff_rankOneQuadrupolePolynomial (a : Spatial) :
    ContDiff ℝ 2 (rankOneQuadrupolePolynomial a) := by
  unfold rankOneQuadrupolePolynomial
  exact ((contDiff_const.mul ((innerSL ℝ a).contDiff.pow 2)).sub
    (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 2

theorem fderiv_rankOneQuadrupolePolynomial_apply (a x v : Spatial) :
    fderiv ℝ (rankOneQuadrupolePolynomial a) x v =
      3 * ⟪a, x⟫_ℝ * ⟪a, v⟫_ℝ - ‖a‖ ^ 2 * ⟪x, v⟫_ℝ := by
  have hLin : HasFDerivAt (fun z : Spatial => ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hNorm := (hasFDerivAt_id x).norm_sq
  have h := (((hLin.pow 2).const_mul (3 : ℝ)).sub (hNorm.const_mul (‖a‖ ^ 2))).const_mul (1 / 2)
  have hEq : (fun y : Spatial => (1 / 2 : ℝ) * (3 * ⟪a, y⟫_ℝ ^ 2 - ‖a‖^2 * ‖y‖^2)) =
      rankOneQuadrupolePolynomial a := by
    funext y
    unfold rankOneQuadrupolePolynomial
    ring
  change HasFDerivAt (fun y : Spatial => (1 / 2 : ℝ) * (3 * ⟪a, y⟫_ℝ ^ 2 - ‖a‖^2 * ‖y‖^2)) _ x at h
  rw [hEq] at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem fderiv_fderiv_rankOneQuadrupolePolynomial_apply (a x u v : Spatial) :
    fderiv ℝ (fderiv ℝ (rankOneQuadrupolePolynomial a)) x u v =
      3 * ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ - ‖a‖ ^ 2 * ⟪u, v⟫_ℝ := by
  let P := rankOneQuadrupolePolynomial a
  have hp : DifferentiableAt ℝ (fderiv ℝ P) x :=
    ((contDiff_rankOneQuadrupolePolynomial a).contDiffAt.fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hEval := hp.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hL : HasFDerivAt (fun z : Spatial => ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hR : HasFDerivAt (fun z : Spatial => ⟪v, z⟫_ℝ) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt
  have hTarget := ((hL.const_mul (3 * ⟪a, v⟫_ℝ)).sub (hR.const_mul (‖a‖^2)))
  have hFun : (fun z => fderiv ℝ P z v) =
      (fun z : Spatial => (3 * ⟪a, v⟫_ℝ) * ⟪a, z⟫_ℝ - ‖a‖^2 * ⟪v, z⟫_ℝ) := by
    funext z
    rw [fderiv_rankOneQuadrupolePolynomial_apply, real_inner_comm z v]
    ring
  rw [hFun] at hEval
  have h := congrArg (fun T : Spatial →L[ℝ] ℝ => T u) (hEval.unique hTarget)
  calc
    _ = 3 * ⟪a, v⟫_ℝ * ⟪a, u⟫_ℝ - ‖a‖^2 * ⟪v, u⟫_ℝ := by
      simpa [P, ContinuousLinearMap.smul_apply, smul_eq_mul] using h
    _ = _ := by rw [real_inner_comm v u]; ring

end Isomerization
