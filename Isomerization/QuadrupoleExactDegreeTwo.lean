import Isomerization.QuadrupoleExtremalFrames
import Isomerization.ExteriorHessianHarmonicity
import Isomerization.SpatialQuadraticExtrema

open Filter Set
open scoped Matrix BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The trace of the interior quadratic Hessian in spatial coordinates. -/
theorem trace_spatialHessianMatrix_spatialQuadratic (a b c d e f : ℝ) (x : Spatial) :
    (spatialHessianMatrix (spatialQuadratic a b c d e f) x).trace = 2 * (a + b + c) := by
  let P := spatialQuadratic a b c d e f
  have hDiff : DifferentiableAt ℝ (fderiv ℝ P) x :=
    (((contDiff_spatialQuadratic a b c d e f).contDiffAt (x := x)).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hForm (u : Spatial) :
      fderiv ℝ (fderiv ℝ P) x u u = fderiv ℝ P u u := by
    have hSym (y : Spatial) : fderiv ℝ P u y = fderiv ℝ P y u := by
      simp only [P, fderiv_spatialQuadratic_apply]
      ring
    have hLin : HasFDerivAt (fun y => fderiv ℝ P y u) (fderiv ℝ P u) x :=
      (fderiv ℝ P u).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y => (hSym y).symm)
    have hEval := hDiff.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    have hEq := congrArg (fun L : Spatial →L[ℝ] ℝ => L u) (hEval.unique hLin)
    simpa using hEq
  change (spatialHessianMatrix P x).trace = _
  simp only [Matrix.trace, Matrix.diag, spatialHessianMatrix, hForm, Fin.sum_univ_three, P,
    fderiv_spatialQuadratic_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  norm_num [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  ring

namespace SpatialSO3

/-- For the exterior potential of a nonzero real trace-free quadratic,
the negative trace region of two labelled quadrupole frames is path
connected for every nonzero symmetric traceless target tensor. -/
theorem isPathConnected_quadrupoleFrames_exteriorQuadratic (axis₀ : UnitSpatialSphere)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    {a b c d e f : ℝ} (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    let F := exteriorHomogeneousPotential 2 (spatialQuadratic a b c d e f)
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1) Q p.2 < 0} := by
  let P := spatialQuadratic a b c d e f
  let F := exteriorHomogeneousPotential 2 P
  have hHom (y : Spatial) (t : ℝ) (_ : 0 < t) : P (t • y) = t ^ 2 * P y :=
    spatialQuadratic_smul a b c d e f y t
  have hSmooth (x : Spatial) (hx : x ≠ 0) : ContDiffAt ℝ 2 F x := by
    have hRadial : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ((-5 : ℤ) : ℝ)) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hRadial' : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (-5 : ℤ)) x := by
      simpa only [Real.rpow_intCast] using hRadial
    exact hRadial'.mul (contDiff_spatialQuadratic a b c d e f).contDiffAt
  have hEuler (y : Spatial) (hy : y ≠ 0) : fderiv ℝ F y y = -3 * F y := by
    have h := euler_fderiv_of_zpow_homogeneous ((hSmooth y hy).differentiableAt (by norm_num))
      (fun t ht => exteriorHomogeneousPotential_smul 2 hHom y ht)
    norm_num at h ⊢
    exact h
  have hZeros : {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ F) z.val = 0}.Countable := by
    rw [show {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ F) z.val = 0} = ∅ from by
      ext z
      have hNe : z.val ≠ 0 := by
        intro h
        have hs := z.property
        simp [h] at hs
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact exterior_quadraticHessian_ne_zero hNe hNonzero]
    exact countable_empty
  have hTr (z : UnitSpatialSphere) : (spatialHessianMatrix F z.val).trace = 0 := by
    have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    exact trace_spatialHessianMatrix_exteriorHomogeneousPotential_unit 2 hz hHom
      (contDiff_spatialQuadratic a b c d e f).contDiffAt
      (by rw [trace_spatialHessianMatrix_spatialQuadratic, hTrace, mul_zero])
  obtain ⟨⟨yp, hp, hvp, _⟩, ⟨yn, hn, hvn, _⟩⟩ :=
    exteriorQuadratic_exists_signed_sphericalExtrema hTrace hNonzero
  let zp : UnitSpatialSphere := ⟨yp, by simpa only [Metric.mem_sphere, dist_zero_right] using hp⟩
  let zn : UnitSpatialSphere := ⟨yn, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  exact isPathConnected_quadrupole_exteriorFrames_of_extrema axis₀ F Q (-3) (by norm_num)
    hSmooth hEuler hZeros hTr hQ hQt hQn zn zp hvn hvp

end SpatialSO3
end Isomerization
