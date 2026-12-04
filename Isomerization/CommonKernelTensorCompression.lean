import Isomerization.CommonKernelOrthogonalCompression
import Isomerization.CapMomentKernelStep

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

private def cartesianMatrixPencil {a : Type*} (A : Fin 3 → Matrix a a ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] Matrix a a ℂ :=
  ∑ i, (LinearMap.proj i).smulRight (A i)

private theorem cartesianMatrixPencil_apply {a : Type*} (A : Fin 3 → Matrix a a ℂ) (e : Fin 3 → ℂ) :
    cartesianMatrixPencil A e = ∑ i, e i • A i := by
  simp only [cartesianMatrixPencil, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem cartesianMatrixPencil_real_eq_sum {a : Type*} (A : Fin 3 → Matrix a a ℂ)
    (d : Fin 3 → ℝ) :
    cartesianMatrixPencil A (fun i => (d i : ℂ)) = ∑ i, d i • A i := by
  ext p q
  simp only [cartesianMatrixPencil_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]

private theorem cartesianMatrixPencil_isHermitian_real {a : Type*} (A : Fin 3 → Matrix a a ℂ)
    (hA : ∀ i, (A i).IsHermitian) (d : Fin 3 → ℝ) :
    (cartesianMatrixPencil A (fun i => (d i : ℂ))).IsHermitian := by
  rw [cartesianMatrixPencil_apply]
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, fun i => (hA i).eq]

/-- Projection onto the common-kernel complement intertwines the
ambient and compressed complex pencils. -/
theorem matrixFamilyCommonKernel_complement_adjoint_pencil_intertwines
    {a : Type*} [Fintype a] [DecidableEq a]
    (A : Fin 3 → Matrix a a ℂ) (hA : ∀ i, (A i).IsHermitian) (e : Fin 3 → ℂ) :
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    Vᴴ * (∑ i, e i • A i) = (∑ i, e i • (Vᴴ * A i * V)) * Vᴴ := by
  intro V
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => congrArg (e i • ·) ?_
  have h : A i * V = V * (Vᴴ * A i * V) :=
    matrixFamilyCommonKernel_complement_intertwines A hA i
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hA i).eq, Matrix.mul_assoc]
    using congrArg Matrix.conjTranspose h

set_option maxHeartbeats 3000000 in
/-- A tensor annihilated by the two pencils on the complex null cone
has no complement--complement coordinates when both compressed pencils
have definite real values. -/
theorem commonKernel_complement_kronecker_coordinates_eq_zero
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Fin 3 → Matrix a a ℂ) (B : Fin 3 → Matrix b b ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (z : a × b → ℂ) (dA dB : Fin 3 → ℝ) :
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    (∑ i, dA i • (Vᴴ * A i * V)).PosDef →
    (∑ i, dB i • (Wᴴ * B i * W)).PosDef →
    (∀ e ∈ complexNullCone, ((∑ i, e i • A i) ⊗ₖ (∑ i, e i • B i)) *ᵥ z = 0) →
    (Vᴴ ⊗ₖ Wᴴ) *ᵥ z = 0 := by
  intro V W hDA hDB hCone
  let L (i : Fin 3) := Vᴴ * A i * V
  let R (i : Fin 3) := Wᴴ * B i * W
  let P := cartesianMatrixPencil L
  let Q := cartesianMatrixPencil R
  let w := (Vᴴ ⊗ₖ Wᴴ) *ᵥ z
  have hP (x : Fin 3 → ℝ) : (P (fun i => (x i : ℂ))).IsHermitian :=
    cartesianMatrixPencil_isHermitian_real L (fun i => Matrix.isHermitian_conjTranspose_mul_mul V (hA i)) x
  have hQ (x : Fin 3 → ℝ) : (Q (fun i => (x i : ℂ))).IsHermitian :=
    cartesianMatrixPencil_isHermitian_real R (fun i => Matrix.isHermitian_conjTranspose_mul_mul W (hB i)) x
  have hDA' : (P (fun i => (dA i : ℂ))).PosDef :=
    (cartesianMatrixPencil_real_eq_sum L dA).symm ▸ hDA
  have hDB' : (Q (fun i => (dB i : ℂ))).PosDef :=
    (cartesianMatrixPencil_real_eq_sum R dB).symm ▸ hDB
  have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ((∑ i, e i • L i) ⊗ₖ Q e) *ᵥ w = 0 := by
    have hAV : Vᴴ * (∑ i, e i • A i) = (∑ i, e i • L i) * Vᴴ :=
      matrixFamilyCommonKernel_complement_adjoint_pencil_intertwines A hA e
    have hBW : Wᴴ * (∑ i, e i • B i) = (∑ i, e i • R i) * Wᴴ :=
      matrixFamilyCommonKernel_complement_adjoint_pencil_intertwines B hB e
    change ((∑ i, e i • L i) ⊗ₖ cartesianMatrixPencil R e) *ᵥ ((Vᴴ ⊗ₖ Wᴴ) *ᵥ z) = 0
    rw [cartesianMatrixPencil_apply, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← hAV, ← hBW,
      Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, hCone e he, Matrix.mulVec_zero]
  have hSlice := linearMoment_kronecker_pencil_annihilates_slices L Q hQ dB hDB' w hTensor
  obtain ⟨e, _, hInv⟩ := exists_complexNullCone_invertible_of_real_pencil_posDef P hP dA hDA'
  have hId := Matrix.nonsing_inv_mul (P e) (isUnit_iff_ne_zero.mpr hInv)
  funext q
  have hAct : P e *ᵥ (fun i => w (i, q.2)) = 0 := by
    change cartesianMatrixPencil L e *ᵥ (fun i => w (i, q.2)) = 0
    rw [cartesianMatrixPencil_apply]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, fun i => hSlice i q.2, smul_zero, Finset.sum_const_zero]
  have h := congrArg (fun v => (P e)⁻¹ *ᵥ v) hAct
  dsimp only at h
  rw [Matrix.mulVec_mulVec, hId, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact congrFun h q.1

/-- Vanishing complement--complement coordinates leave exactly three
tensor blocks in the reconstruction. -/
theorem submoduleOrthonormalBasisMatrix_kronecker_three_block_decomposition
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (S : Submodule ℂ (EuclideanSpace ℂ a)) (T : Submodule ℂ (EuclideanSpace ℂ b))
    (z : a × b → ℂ) :
    let U := submoduleOrthonormalBasisMatrix S
    let V := submoduleOrthonormalBasisMatrix Sᗮ
    let W := submoduleOrthonormalBasisMatrix T
    let X := submoduleOrthonormalBasisMatrix Tᗮ
    (Vᴴ ⊗ₖ Xᴴ) *ᵥ z = 0 →
    z = (U ⊗ₖ W) *ᵥ ((Uᴴ ⊗ₖ Wᴴ) *ᵥ z) +
      (U ⊗ₖ X) *ᵥ ((Uᴴ ⊗ₖ Xᴴ) *ᵥ z) +
      (V ⊗ₖ W) *ᵥ ((Vᴴ ⊗ₖ Wᴴ) *ᵥ z) := by
  intro U V W X hZero
  have hLeft : U * Uᴴ + V * Vᴴ = 1 := (submoduleOrthonormalBasisMatrix_orthogonal_decomposition S).2.2
  have hRight : W * Wᴴ + X * Xᴴ = 1 := (submoduleOrthonormalBasisMatrix_orthogonal_decomposition T).2.2
  have hIdentity : ((U * Uᴴ + V * Vᴴ) ⊗ₖ (W * Wᴴ + X * Xᴴ)) = 1 := by
    rw [hLeft, hRight, Matrix.one_kronecker_one]
  have hApply := congrArg (fun M : Matrix (a × b) (a × b) ℂ => M *ᵥ z) hIdentity
  simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_kronecker_mul,
    Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hZero, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at hApply
  exact hApply.symm.trans (add_right_comm _ _ _)

/-- The three embeddings in the reduced tensor reconstruction are
pairwise orthogonal. -/
theorem submoduleOrthonormalBasisMatrix_kronecker_three_blocks_pairwise_orthogonal
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (S : Submodule ℂ (EuclideanSpace ℂ a)) (T : Submodule ℂ (EuclideanSpace ℂ b)) :
    let U := submoduleOrthonormalBasisMatrix S
    let V := submoduleOrthonormalBasisMatrix Sᗮ
    let W := submoduleOrthonormalBasisMatrix T
    let X := submoduleOrthonormalBasisMatrix Tᗮ
    (U ⊗ₖ W)ᴴ * (U ⊗ₖ X) = 0 ∧
    (U ⊗ₖ W)ᴴ * (V ⊗ₖ W) = 0 ∧
    (U ⊗ₖ X)ᴴ * (V ⊗ₖ W) = 0 := by
  intro U V W X
  have hUV : Uᴴ * V = 0 := (submoduleOrthonormalBasisMatrix_orthogonal_decomposition S).1
  have hWX : Wᴴ * X = 0 := (submoduleOrthonormalBasisMatrix_orthogonal_decomposition T).1
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hWX, Matrix.kronecker_zero]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUV, Matrix.zero_kronecker]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUV, Matrix.zero_kronecker]

end Isomerization
