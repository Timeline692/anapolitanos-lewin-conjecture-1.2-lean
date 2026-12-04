import Isomerization.CommonKernelOrthogonalCompression
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators Matrix Kronecker InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Every complex evaluation of a matrix pencil annihilates its
common-kernel basis. -/
theorem matrixFamilyCommonKernel_pencil_mul_basisMatrix_eq_zero
    {a ι : Type*} [Fintype a] [DecidableEq a] [Fintype ι]
    (A : ι → Matrix a a ℂ) (e : ι → ℂ) :
    (∑ i, e i • A i) * submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A) = 0 := by
  simp only [Matrix.sum_mul, Matrix.smul_mul, matrixFamilyCommonKernel_basisMatrix_mul_eq_zero,
    smul_zero, Finset.sum_const_zero]

/-- For a Hermitian coordinate family, the adjoint kernel embedding
also annihilates the complex pencil from the left. -/
theorem matrixFamilyCommonKernel_basisMatrix_adjoint_mul_pencil_eq_zero
    {a ι : Type*} [Fintype a] [DecidableEq a] [Fintype ι]
    (A : ι → Matrix a a ℂ) (hA : ∀ i, (A i).IsHermitian) (e : ι → ℂ) :
    (submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A))ᴴ * (∑ i, e i • A i) = 0 := by
  have hKill (i : ι) : (submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A))ᴴ * A i = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, (hA i).eq] using
      congrArg Matrix.conjTranspose (matrixFamilyCommonKernel_basisMatrix_mul_eq_zero A i)
  simp only [Matrix.mul_sum, Matrix.mul_smul, hKill, smul_zero, Finset.sum_const_zero]

private theorem kronecker_sandwich
    {a b p q r s : Type*} [Fintype a] [Fintype b]
    (U : Matrix a p ℂ) (W : Matrix b q ℂ) (V : Matrix a r ℂ) (X : Matrix b s ℂ)
    (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    (U ⊗ₖ W)ᴴ * (A ⊗ₖ B) * (V ⊗ₖ X) = (Uᴴ * A * V) ⊗ₖ (Wᴴ * B * X) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

private theorem kronecker_sandwich_two_terms
    {a b p q r s : Type*} [Fintype a] [Fintype b]
    (U : Matrix a p ℂ) (W : Matrix b q ℂ) (V : Matrix a r ℂ) (X : Matrix b s ℂ)
    (A₁ A₂ : Matrix a a ℂ) (B₁ B₂ : Matrix b b ℂ) (c₁ c₂ : ℂ) :
    (U ⊗ₖ W)ᴴ * (c₁ • (A₁ ⊗ₖ B₂) + c₂ • (A₂ ⊗ₖ B₁)) * (V ⊗ₖ X) =
      c₁ • ((Uᴴ * A₁ * V) ⊗ₖ (Wᴴ * B₂ * X)) +
      c₂ • ((Uᴴ * A₂ * V) ⊗ₖ (Wᴴ * B₁ * X)) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, kronecker_sandwich]

set_option maxHeartbeats 3500000 in
/-- The two cubic dipole--quadrupole terms are block diagonal between
the three tensor sectors with at least one common-kernel factor. -/
theorem matrixFamilyCommonKernel_cubic_tensor_block_restrictions
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Fin 3 → Matrix a a ℂ) (B : Fin 3 → Matrix b b ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (A₂ : Matrix a a ℂ) (B₂ : Matrix b b ℂ) (e : Fin 3 → ℂ) (c₁ c₂ : ℂ) :
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    let A₁ := ∑ i, e i • A i
    let B₁ := ∑ i, e i • B i
    let K := c₁ • (A₁ ⊗ₖ B₂) + c₂ • (A₂ ⊗ₖ B₁)
    (U ⊗ₖ W)ᴴ * K = 0 ∧ K * (U ⊗ₖ W) = 0 ∧
    (U ⊗ₖ X)ᴴ * K * (V ⊗ₖ W) = 0 ∧
    (V ⊗ₖ W)ᴴ * K * (U ⊗ₖ X) = 0 ∧
    (U ⊗ₖ X)ᴴ * K * (U ⊗ₖ X) = c₂ • ((Uᴴ * A₂ * U) ⊗ₖ (Xᴴ * B₁ * X)) ∧
    (V ⊗ₖ W)ᴴ * K * (V ⊗ₖ W) = c₁ • ((Vᴴ * A₁ * V) ⊗ₖ (Wᴴ * B₂ * W)) := by
  intro U V W X A₁ B₁ K
  have hAL : Uᴴ * A₁ = 0 := matrixFamilyCommonKernel_basisMatrix_adjoint_mul_pencil_eq_zero A hA e
  have hBL : Wᴴ * B₁ = 0 := matrixFamilyCommonKernel_basisMatrix_adjoint_mul_pencil_eq_zero B hB e
  have hAR : A₁ * U = 0 := matrixFamilyCommonKernel_pencil_mul_basisMatrix_eq_zero A e
  have hBR : B₁ * W = 0 := matrixFamilyCommonKernel_pencil_mul_basisMatrix_eq_zero B e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [K]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hAL, hBL]
    simp only [Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, add_zero]
  · dsimp only [K]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hAR, hBR]
    simp only [Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, add_zero]
  · dsimp only [K]
    rw [kronecker_sandwich_two_terms, hAL, Matrix.mul_assoc Xᴴ B₁ W, hBR]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, add_zero]
  · dsimp only [K]
    rw [kronecker_sandwich_two_terms, Matrix.mul_assoc Vᴴ A₁ U, hAR, hBL]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, add_zero]
  · dsimp only [K]
    rw [kronecker_sandwich_two_terms, hAL, Matrix.zero_mul, Matrix.zero_kronecker, smul_zero, zero_add]
  · dsimp only [K]
    rw [kronecker_sandwich_two_terms, hBL, Matrix.zero_mul, Matrix.kronecker_zero, smul_zero, add_zero]

end Isomerization
