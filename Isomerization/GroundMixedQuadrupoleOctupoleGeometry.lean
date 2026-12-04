import Isomerization.GroundMixedOctupoleQuadrupoleContinuity

open Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The right-source orientation formula is the octupole–quadrupole
pairing with the labelled frame variables in reverse order. -/
theorem continuous_and_isPathConnected_of_quadrupoleOctupole_source_coefficient
    (axis₀ : UnitSpatialSphere) (C : SpatialSymmetricCubic) (hCt : C.Tracefree) (hCn : C.Nonzero)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (P : SpatialSO3 × SpatialSO3 → ℝ)
    (hP : ∀ U V, P (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial)
        (axis axis₀ V⁻¹).val) * rotateQuadrupole (V⁻¹ * U) Q)) :
    Continuous P ∧ IsPathConnected {p | P p < 0} := by
  let P' (p : SpatialSO3 × SpatialSO3) := P p.swap
  have hP' (U V : SpatialSO3) : P' (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial)
        (axis axis₀ U⁻¹).val) * rotateQuadrupole (U⁻¹ * V) Q) := hP V U
  have hCont : Continuous P' := continuous_of_octupoleQuadrupole_source_coefficient axis₀ C Q P' hP'
  have hPath : IsPathConnected {p | P' p < 0} :=
    isPathConnected_of_octupoleQuadrupole_source_coefficient axis₀ C hCt hCn Q hQ hQt hQn P' hP'
  refine ⟨by simpa only [P', Function.comp_apply, Prod.swap_swap] using hCont.comp continuous_swap, ?_⟩
  have hSet : Prod.swap '' {p | P' p < 0} = {p | P p < 0} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨p.swap, by simpa only [mem_setOf_eq, P', Prod.swap_swap] using hp, Prod.swap_swap p⟩
  exact hSet ▸ hPath.image continuous_swap

end Isomerization
