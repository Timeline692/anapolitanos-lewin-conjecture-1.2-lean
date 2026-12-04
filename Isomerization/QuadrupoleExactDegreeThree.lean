import Isomerization.QuadrupoleExtremalFrames
import Isomerization.ExteriorCubicHarmonic

open Set
open scoped Matrix BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4000000 in
/-- The three trace-free slice conditions imply that the cubic is harmonic. -/
theorem SpatialSymmetricCubic.trace_spatialHessianMatrix_polynomial (C : SpatialSymmetricCubic)
    (hTrace : C.Tracefree) (x : Spatial) : (spatialHessianMatrix C.polynomial x).trace = 0 := by
  have h₀ := hTrace 0
  have h₁ := hTrace 1
  have h₂ := hTrace 2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, spatialHessianMatrix,
    EuclideanSpace.basisFun_apply, C.fderiv_fderiv_polynomial_apply_basis,
    SpatialSymmetricCubic.slicePolynomial, fderiv_spatialQuadratic_apply]
  norm_num [SpatialSymmetricCubic.slice, EuclideanSpace.single_apply, Fin.ext_iff,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ] at h₀ h₁ h₂ ⊢
  linear_combination (6 * x 0) * h₀ + (6 * x 1) * h₁ + (6 * x 2) * h₂

namespace SpatialSO3

/-- The strict negative trace region of a nonzero harmonic cubic exterior
potential paired with a nonzero traceless quadrupole is path connected. -/
theorem isPathConnected_quadrupoleFrames_exteriorCubic (axis₀ : UnitSpatialSphere)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    {C : SpatialSymmetricCubic} (hTrace : C.Tracefree) (hNonzero : C.Nonzero) :
    let F := exteriorHomogeneousPotential 3 C.polynomial
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1) Q p.2 < 0} := by
  let F := exteriorHomogeneousPotential 3 C.polynomial
  have hZeros : {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ F) z.val = 0}.Countable := by
    have hFin := C.finite_sphere_exteriorHessianZeros hTrace hNonzero
    apply (hFin.preimage Subtype.val_injective.injOn).countable.mono
    intro z hz
    exact ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using z.property, hz⟩
  obtain ⟨⟨yp, hp, hvp⟩, ⟨yn, hn, hvn⟩⟩ := C.polynomial_exists_positive_negative_on_sphere hNonzero
  let zp : UnitSpatialSphere := ⟨yp, by simpa only [Metric.mem_sphere, dist_zero_right] using hp⟩
  let zn : UnitSpatialSphere := ⟨yn, by simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  exact isPathConnected_quadrupole_exteriorHomogeneousPotential axis₀ 3 C.polynomial Q
    C.contDiff_polynomial (fun y t _ => C.polynomial_smul y t)
    (fun z => C.trace_spatialHessianMatrix_polynomial hTrace z.val) hZeros hQ hQt hQn zn zp hvn hvp

end SpatialSO3
end Isomerization
