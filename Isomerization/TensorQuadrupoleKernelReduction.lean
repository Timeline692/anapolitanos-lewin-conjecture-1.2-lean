import Isomerization.CommonKernelTensorCompression

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Swapping the two tensor indices commutes with Kronecker action
after swapping the factors. -/
theorem kronecker_mulVec_swap
    {a b c d : Type*} [Fintype c] [Fintype d]
    (A : Matrix a c ℂ) (B : Matrix b d ℂ) (z : c × d → ℂ) :
    (B ⊗ₖ A) *ᵥ (fun p : d × c => z (p.2, p.1)) =
      fun p : b × a => ((A ⊗ₖ B) *ᵥ z) (p.2, p.1) := by
  funext p
  change (∑ i : d × c, B p.1 i.1 * A p.2 i.2 * z (i.2, i.1)) =
    ∑ i : c × d, A p.2 i.1 * B p.1 i.2 * z i
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * z (i, j)) (mul_comm _ _)

/-- A definite left pencil and a right quadratic moment with trivial
common kernel annihilate no nonzero fixed tensor on the whole cone. -/
theorem eq_zero_of_definitePencil_kronecker_quadraticMoment
    {a b : Type*} [Fintype a] [Fintype b]
    (P : (Fin 3 → ℂ) →ₗ[ℂ] Matrix a a ℂ)
    (hP : ∀ d : Fin 3 → ℝ, (P (fun i => (d i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hD : (P (fun i => (d i : ℂ))).PosDef)
    (Q : Fin 3 → Fin 3 → Matrix b b ℂ)
    (hSym : ∀ i j, Q i j = Q j i) (hTrace : ∑ i, Q i i = 0)
    (hKernel : ∀ w : b → ℂ, (∀ i j, Q i j *ᵥ w = 0) → w = 0)
    (z : a × b → ℂ)
    (hCone : ∀ e ∈ complexNullCone, (P e ⊗ₖ (∑ i, ∑ j, (e i * e j) • Q i j)) *ᵥ z = 0) :
    z = 0 := by
  let w (p : b × a) := z (p.2, p.1)
  have hSwap (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ((∑ i, ∑ j, (e i * e j) • Q i j) ⊗ₖ P e) *ᵥ w = 0 := by
    change _ *ᵥ (fun p : b × a => z (p.2, p.1)) = 0
    rw [kronecker_mulVec_swap, hCone e he]
    rfl
  have hSlices := quadraticMoment_kronecker_pencil_annihilates_slices Q hSym hTrace P hP d hD w hSwap
  funext p
  exact congrFun (hKernel (fun j => w (j, p.1)) (fun i j => hSlices i j p.1)) p.2

open private cartesianMatrixPencil cartesianMatrixPencil_apply cartesianMatrixPencil_isHermitian_real
  cartesianMatrixPencil_real_eq_sum from Isomerization.CommonKernelTensorCompression in
set_option maxHeartbeats 4000000 in
/-- A cone tensor identity with a definite complementary dipole
restricts the fixed tensor to the left common kernel. -/
theorem leftCommonKernel_reconstruct_of_pencil_kronecker_quadraticMoment
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Fin 3 → Matrix a a ℂ) (hA : ∀ i, (A i).IsHermitian)
    (Q : Fin 3 → Fin 3 → Matrix b b ℂ)
    (hSym : ∀ i j, Q i j = Q j i) (hTrace : ∑ i, Q i i = 0)
    (hKernel : ∀ w : b → ℂ, (∀ i j, Q i j *ᵥ w = 0) → w = 0)
    (z : a × b → ℂ) (d : Fin 3 → ℝ) :
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    (∑ i, d i • (Vᴴ * A i * V)).PosDef →
    (∀ e ∈ complexNullCone,
      ((∑ i, e i • A i) ⊗ₖ (∑ i, ∑ j, (e i * e j) • Q i j)) *ᵥ z = 0) →
    (Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z = 0 ∧
    z = (U ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ((Uᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z) := by
  intro U V hD hCone
  let D (i : Fin 3) := Vᴴ * A i * V
  let P := cartesianMatrixPencil D
  let w := (Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z
  have hP (x : Fin 3 → ℝ) : (P (fun i => (x i : ℂ))).IsHermitian :=
    cartesianMatrixPencil_isHermitian_real D (fun i => Matrix.isHermitian_conjTranspose_mul_mul V (hA i)) x
  have hD' : (P (fun i => (d i : ℂ))).PosDef :=
    (cartesianMatrixPencil_real_eq_sum D d).symm ▸ hD
  have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      (P e ⊗ₖ (∑ i, ∑ j, (e i * e j) • Q i j)) *ᵥ w = 0 := by
    let R := ∑ i, ∑ j, (e i * e j) • Q i j
    have hInter : Vᴴ * (∑ i, e i • A i) = (∑ i, e i • D i) * Vᴴ :=
      matrixFamilyCommonKernel_complement_adjoint_pencil_intertwines A hA e
    change (cartesianMatrixPencil D e ⊗ₖ R) *ᵥ ((Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z) = 0
    rw [cartesianMatrixPencil_apply, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← hInter,
      show R * 1 = 1 * R by rw [Matrix.mul_one, Matrix.one_mul],
      Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec, hCone e he, Matrix.mulVec_zero]
  have hZero : w = 0 := eq_zero_of_definitePencil_kronecker_quadraticMoment P hP d hD' Q hSym hTrace
    hKernel w hTensor
  have hIdentity : ((U * Uᴴ + V * Vᴴ) ⊗ₖ (1 : Matrix b b ℂ)) = 1 := by
    have h := (submoduleOrthonormalBasisMatrix_orthogonal_decomposition (matrixFamilyCommonKernel A)).2.2
    change U * Uᴴ + V * Vᴴ = 1 at h
    rw [h, Matrix.one_kronecker_one]
  have hU : (U * Uᴴ) ⊗ₖ (1 : Matrix b b ℂ) = (U ⊗ₖ (1 : Matrix b b ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix b b ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hV : (V * Vᴴ) ⊗ₖ (1 : Matrix b b ℂ) = (V ⊗ₖ (1 : Matrix b b ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h := congrArg (fun M : Matrix (a × b) (a × b) ℂ => M *ᵥ z) hIdentity
  change (Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z = 0 at hZero
  simp only [Matrix.add_kronecker, hU, hV, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    hZero, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h
  exact ⟨hZero, h.symm⟩

/-- The mirrored reduction swaps tensor coordinates only. -/
theorem rightCommonKernel_reconstruct_of_quadraticMoment_kronecker_pencil
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (Q : Fin 3 → Fin 3 → Matrix a a ℂ)
    (hSym : ∀ i j, Q i j = Q j i) (hTrace : ∑ i, Q i i = 0)
    (hKernel : ∀ w : a → ℂ, (∀ i j, Q i j *ᵥ w = 0) → w = 0)
    (B : Fin 3 → Matrix b b ℂ) (hB : ∀ i, (B i).IsHermitian)
    (z : a × b → ℂ) (d : Fin 3 → ℝ) :
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    (∑ i, d i • (Vᴴ * B i * V)).PosDef →
    (∀ e ∈ complexNullCone,
      ((∑ i, ∑ j, (e i * e j) • Q i j) ⊗ₖ (∑ i, e i • B i)) *ᵥ z = 0) →
    ((1 : Matrix a a ℂ) ⊗ₖ Vᴴ) *ᵥ z = 0 ∧
    z = ((1 : Matrix a a ℂ) ⊗ₖ U) *ᵥ (((1 : Matrix a a ℂ) ⊗ₖ Uᴴ) *ᵥ z) := by
  intro U V hD hCone
  have hSwap (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ((∑ i, e i • B i) ⊗ₖ (∑ i, ∑ j, (e i * e j) • Q i j)) *ᵥ
        (fun p : b × a => z (p.2, p.1)) = 0 := by
    rw [kronecker_mulVec_swap, hCone e he]
    rfl
  obtain ⟨hZero, hRec⟩ := leftCommonKernel_reconstruct_of_pencil_kronecker_quadraticMoment
    B hB Q hSym hTrace hKernel (fun p : b × a => z (p.2, p.1)) d hD hSwap
  simp only [kronecker_mulVec_swap] at hZero hRec
  exact ⟨funext fun p => congrFun hZero (p.2, p.1), funext fun p => congrFun hRec (p.2, p.1)⟩

end Isomerization
