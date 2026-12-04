import Isomerization.AssignmentSourcePackage
import Isomerization.FragmentRotation

noncomputable section

namespace Isomerization

/-- The bound on the nuclear offsets has one value for all independent
orientations of the two fixed fragments. -/
theorem sourceScale_rotate (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    sourceScale m ν
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) = sourceScale m ν Z₁ Z₂ := by
  simp only [sourceScale, shapeRadius, rotateConfiguration_apply, LinearIsometryEquiv.norm_map]

/-- The nuclear shape dipole transforms by the fragment's own rotation. -/
theorem fragmentShapeDipole_rotate (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool)
    (Z : Configuration (nuclearFragment m ν a)) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    fragmentShapeDipole m ν a (rotateConfiguration (nuclearFragment m ν a) U Z) =
      U (fragmentShapeDipole m ν a Z) := by
  simp only [fragmentShapeDipole, rotateConfiguration_apply, map_sum, map_smul]

end Isomerization
