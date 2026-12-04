import Isomerization.QuadrupoleAllSpectra
import Isomerization.SpatialHessianMatrix
import Isomerization.ExteriorQuadraticHarmonic

open Set
open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- Use the actual second Fréchet derivative of a potential on the unit
sphere as the Hessian field in the labelled quadrupole theorem. -/
theorem isPathConnected_quadrupole_exteriorFrames_of_signs (axis₀ : UnitSpatialSphere)
    (f : Spatial → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hf : ∀ x ≠ 0, ContDiffAt ℝ 2 f x)
    (hZeros : {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ f) z.val = 0}.Countable)
    (hTrace : ∀ z : UnitSpatialSphere, (spatialHessianMatrix f z.val).trace = 0)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (zneg zpos : UnitSpatialSphere)
    (hNeg : (spatialHessianMatrix f zneg.val).det < 0)
    (hPos : 0 < (spatialHessianMatrix f zpos.val).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix f z.val) p.1) Q p.2 < 0} := by
  have hNe (z : UnitSpatialSphere) : z.val ≠ 0 := by
    intro hz
    have hp := z.property
    simp [hz] at hp
  refine isPathConnected_quadrupole_bodyFrames_allSpectra axis₀
    (fun z => spatialHessianMatrix f z.val) Q
    (continuous_spatialHessianMatrix_unitSphere (fun x hx => (hf x hx).contDiffWithinAt))
    ?_ (fun z => spatialHessianMatrix_transpose (hf z.val (hNe z)))
    hTrace hQ hQt hQn zneg zpos hNeg hPos
  exact hZeros.mono fun z hz => (spatialHessianMatrix_eq_zero_iff f z.val).mp hz

/-- A nonzero quadratic interior potential produces an exterior Hessian
with no zeros on the direction sphere. -/
theorem exteriorQuadratic_spatialHessianMatrix_ne_zero
    {a b c d e f : ℝ}
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) (z : UnitSpatialSphere) :
    spatialHessianMatrix (exteriorHomogeneousPotential 2 (spatialQuadratic a b c d e f)) z.val ≠ 0 := by
  have hNe : z.val ≠ 0 := by
    intro hz
    have hp := z.property
    simp [hz] at hp
  intro h
  exact exterior_quadraticHessian_ne_zero hNe hNonzero
    ((spatialHessianMatrix_eq_zero_iff _ z.val).mp h)

end Isomerization.SpatialSO3
