import Isomerization.FragmentTranslationMetricVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Metric Set Function
open scoped ContDiff BigOperators

noncomputable section
namespace Isomerization

local notation "End" => Spatial →L[ℝ] Spatial

/-- The logarithm of the one-electron differential determinant. -/
def fragmentTranslationOperatorLogDet (A : End) : ℝ := Real.log A.det

def fragmentTranslationOperatorLogDetDomain : Set End := {A | A.det ≠ 0}

theorem isOpen_fragmentTranslationOperatorLogDetDomain :
    IsOpen fragmentTranslationOperatorLogDetDomain :=
  isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const

theorem contDiff_spatialEnd_det : ContDiff ℝ ∞ (fun A : End => A.det) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M (A : End) := LinearMap.toMatrix b b A.toLinearMap
  have hEntry (i j : Fin 3) : ContDiff ℝ ∞ (fun A : End => M A i j) := by
    simp only [M, b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      ((contDiff_id : ContDiff ℝ ∞ (id : End → End)).clm_apply contDiff_const)
  have hDet : (fun A : End => A.det) = fun A : End => (M A).det :=
    funext fun A => (LinearMap.det_toMatrix b A.toLinearMap).symm
  rw [hDet]
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro p _
  exact contDiff_const.mul (contDiff_prod fun i _ => hEntry (p i) i)

theorem contDiffOn_fragmentTranslationOperatorLogDet :
    ContDiffOn ℝ ∞ fragmentTranslationOperatorLogDet fragmentTranslationOperatorLogDetDomain :=
  contDiff_spatialEnd_det.contDiffOn.log (fun _ hA => hA)

theorem mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one {A : End}
    (hA : ‖A - 1‖ ≤ 1 / 2) : A ∈ fragmentTranslationOperatorLogDetDomain := by
  let R := Ring.inverse A
  have hMul : R * A = 1 := Ring.inverse_mul_cancel A (isUnit_of_half_close_to_one hA)
  have hD := congrArg (fun D : End => D.det) hMul
  change LinearMap.det (R.toLinearMap * A.toLinearMap) = LinearMap.det (1 : Spatial →ₗ[ℝ] Spatial) at hD
  rw [map_mul, map_one] at hD
  intro hZero
  change LinearMap.det A.toLinearMap = 0 at hZero
  rw [hZero, mul_zero] at hD
  exact zero_ne_one hD

set_option maxSynthPendingDepth 4 in
/-- The first three operator derivatives of the logarithmic determinant are
uniformly bounded on the closed half-ball about the identity. -/
theorem exists_fragmentTranslationOperatorLogDet_jet_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ A : End, ‖A - 1‖ ≤ 1 / 2 →
      ‖fderiv ℝ fragmentTranslationOperatorLogDet A‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ fragmentTranslationOperatorLogDet) A‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ fragmentTranslationOperatorLogDet)) A‖ ≤ B := by
  let U := fragmentTranslationOperatorLogDetDomain
  let S := closedBall (1 : End) (1 / 2)
  have hSU : S ⊆ U := by
    intro A hA
    apply mem_fragmentTranslationOperatorLogDetDomain_of_half_close_to_one
    simpa only [S, mem_closedBall, dist_eq_norm] using hA
  have hU : IsOpen U := isOpen_fragmentTranslationOperatorLogDetDomain
  have hS : IsCompact S := isCompact_closedBall _ _
  have hD₁ := contDiffOn_fragmentTranslationOperatorLogDet.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hD₂ := hD₁.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hD₃ := hD₂.fderiv_of_isOpen (m := ∞) hU (by simp)
  obtain ⟨B₁, h₁⟩ := hS.bddAbove_image (hD₁.continuousOn.norm.mono hSU)
  obtain ⟨B₂, h₂⟩ := hS.bddAbove_image (hD₂.continuousOn.norm.mono hSU)
  obtain ⟨B₃, h₃⟩ := hS.bddAbove_image (hD₃.continuousOn.norm.mono hSU)
  let B := max 0 (max B₁ (max B₂ B₃))
  refine ⟨B, le_max_left _ _, fun A hA => ?_⟩
  have hMem : A ∈ S := by simpa only [S, mem_closedBall, dist_eq_norm] using hA
  exact ⟨(h₁ (mem_image_of_mem _ hMem)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (h₂ (mem_image_of_mem _ hMem)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (h₃ (mem_image_of_mem _ hMem)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

end Isomerization
