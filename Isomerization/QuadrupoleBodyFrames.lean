import Isomerization.QuadrupoleTraceConnectivity

open Set
open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- The exterior Hessian evaluated in body coordinates at Uᵀe and transported
back into laboratory coordinates. -/
def rotatedHessianField (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (U : SpatialSO3) :
    Matrix (Fin 3) (Fin 3) ℝ := U.val * H (axis e U⁻¹) * U.valᵀ

theorem continuous_rotatedHessianField (e : UnitSpatialSphere)
    {H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ} (hH : Continuous H) :
    Continuous (rotatedHessianField e H) := by
  have hU : Continuous (fun U : SpatialSO3 => U.val) := continuous_subtype_val
  exact (hU.mul (hH.comp ((continuous_axis e).comp continuous_inverse))).mul hU.matrix_transpose

theorem rotatedHessianField_eq_zero_iff (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (U : SpatialSO3) :
    rotatedHessianField e H U = 0 ↔ H (axis e U⁻¹) = 0 :=
  orbit_eq_zero_iff _ U

theorem rotatedHessianField_trace (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (U : SpatialSO3) :
    Matrix.trace (rotatedHessianField e H U) = Matrix.trace (H (axis e U⁻¹)) :=
  trace_orbit_tensor _ U

theorem rotatedHessianField_det (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (U : SpatialSO3) :
    Matrix.det (rotatedHessianField e H U) = Matrix.det (H (axis e U⁻¹)) := by
  simp only [rotatedHessianField, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.mp U.property).2, one_mul, mul_one]

/-- Puncturing the direction sphere at the Hessian zeros leaves a
path-connected active set of labelled source rotations. -/
theorem isPathConnected_nonzero_rotatedHessianField (e : UnitSpatialSphere)
    {H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : Continuous H) (hZeros : {z | H z = 0}.Countable) :
    IsPathConnected {U | rotatedHessianField e H U ≠ 0} := by
  let S : Set UnitSpatialSphere := {z | H z = 0}ᶜ
  have hOpen : IsOpen S := (isClosed_eq hH continuous_const).isOpen_compl
  have hSphere : IsPathConnected S := isPathConnected_unitSpatialSphere_compl_countable hZeros
  have hSource : IsPathConnected (axis e ⁻¹' S) := isPathConnected_preimage_of_openProjection
    (continuous_axis e) (isOpenMap_axis e) hOpen hSphere (fun a _ => (isPathConnected_axis_fibre e a).isConnected)
  have hEq : (fun U : SpatialSO3 => U⁻¹) '' (axis e ⁻¹' S) =
      {U | rotatedHessianField e H U ≠ 0} := by
    ext U
    constructor
    · rintro ⟨V, hV, rfl⟩
      simpa only [mem_setOf_eq, ne_eq, rotatedHessianField_eq_zero_iff, inv_inv] using hV
    · intro hU
      refine ⟨U⁻¹, ?_, inv_inv U⟩
      change H (axis e U⁻¹) ≠ 0
      exact fun h => hU ((rotatedHessianField_eq_zero_iff e H U).mpr h)
  exact hEq ▸ hSource.image continuous_inverse

/-- The quadrupole criterion on the actual pair of body-frame rotations.
Only the connected negative fibre at a single active Hessian remains an
input once the zeros of the body Hessian are countable. -/
theorem isPathConnected_quadrupole_bodyFrames_of_fibre (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hH : Continuous H) (hZeros : {z | H z = 0}.Countable)
    (hSym : ∀ z, (H z)ᵀ = H z) (hTrace : ∀ z, Matrix.trace (H z) = 0)
    (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (U₀ : SpatialSO3) (hU₀ : rotatedHessianField e H U₀ ≠ 0)
    (hFibre : IsPathConnected {V | traceOrbit (rotatedHessianField e H U₀) Q V < 0}) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField e H p.1) Q p.2 < 0} := by
  refine isPathConnected_quadrupole_traceRegion_of_fibre (rotatedHessianField e H) Q
    (continuous_rotatedHessianField e hH) ?_ ?_ hQ hQt hQn
    (isPathConnected_nonzero_rotatedHessianField e hH hZeros).isConnected.isPreconnected
    U₀ hU₀ hFibre
  · intro U
    exact transpose_orbit _ (hSym _) U
  · intro U
    exact (rotatedHessianField_trace e H U).trans (hTrace _)

end Isomerization.SpatialSO3
