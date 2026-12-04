import Isomerization.GroundCapDipoleSeparation
import Isomerization.GroundMixedAxialRotation

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

/-- In a cap basis, columns belonging to the next common-kernel subspace
are annihilated by all of the corresponding compressed matrices. -/
theorem capGroundBasisMatrix_mul_eq_zero_of_columns_in_compressionNext
    {E a b I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype a] [DecidableEq a]
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W) (A : I → Matrix a a ℂ) (V : Matrix a b ℂ)
    (hV : ∀ j, (basis.equivFun.symm (V.col j) : W).val ∈
      capCompressionNext W (fun i => capGroundBasisMatrixLift W basis (A i))) :
    ∀ i, A i * V = 0 := by
  intro i
  apply Matrix.ext
  intro r j
  let w := basis.equivFun.symm (V.col j)
  let M := capGroundBasisMatrixLift W basis (A i)
  have hProjection : W.starProjection (M w.val) = 0 :=
    (mem_capCompressionNext.mp (hV j)).2 i
  have hCompress : capCompressedLinearMap W M w = 0 := Subtype.ext hProjection
  have hCoords : (fun k => basis.repr w k) = V.col j := basis.equivFun.apply_symm_apply _
  have hMat := capCompressedGroundBasisMatrixLift_toMatrix W basis (A i)
  have hVec : A i *ᵥ V.col j = 0 := by
    rw [← hMat, ← hCoords, LinearMap.toMatrix_mulVec_repr]
    change (fun k => basis.repr (capCompressedLinearMap W M w) k) = 0
    simp only [hCompress, map_zero, Finsupp.coe_zero]
  exact congrFun hVec r

open private bodyFrameComplexAxialChargeMoment_rotation from Isomerization.GroundMixedAxialRotation in
open private bodyFrameComplexAxialSpinMatrixEntry from Isomerization.GroundCoulombNullIntegration in
/-- Rotation of the physical axial matrix amounts to the dual rotation
of the complex direction in its body-frame matrix. -/
theorem bodyFrameComplexAxialGroundMatrix_dualRotation
    {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (e : Fin 3 → ℂ) (d : ℕ) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U e d u =
      bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
        (complexSpatialDualRotation U e) d u := by
  ext i j
  simp only [bodyFrameComplexAxialGroundMatrix, bodyFrameComplexAxialSpinMatrixEntry,
    bodyFrameComplexAxialChargeMoment_rotation m ν side Z U e d]

/-- On a physical ground family contained in the common dipole kernel,
both lower axial matrices vanish in all rotated frames. -/
theorem bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_dipoleKernel
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j))
    (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hKernel : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      u i * V = 0)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (d : ℕ) (hd : d < 2) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U e d v = 0 := by
  interval_cases d
  · exact bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν side Z U e v hN
  · have hComp (i : Fin 3) :
        bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) v i = 0 := by
      rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν side Z _ u v V hFamily hk hN.le hu hv i,
        Matrix.mul_assoc, hKernel, Matrix.mul_zero]
    rw [bodyFrameComplexAxialGroundMatrix_dualRotation,
      bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν side Z _ hk hN.le v hv]
    simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, hComp, smul_zero, Finset.sum_const_zero]

end Isomerization
