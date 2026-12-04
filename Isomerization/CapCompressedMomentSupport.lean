import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section
namespace Isomerization

/-- A zero real trace pairing of two positive semidefinite matrices forces
the first matrix to annihilate the range of the second. -/
theorem psd_mul_eq_zero_of_re_trace_mul_eq_zero {n : Type*} [Fintype n]
    (K T : Matrix n n ℂ) (hK : K.PosSemidef) (hT : T.PosSemidef)
    (hZero : (K * T).trace.re = 0) : K * T = 0 := by
  classical
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg
  change K = Aᴴ * A at hA
  change T = Bᴴ * B at hB
  let X := A * Bᴴ
  have hTrace : (K * T).trace = (Xᴴ * X).trace := by
    rw [hA, hB, ← Matrix.mul_assoc (Aᴴ * A) Bᴴ B, Matrix.trace_mul_comm]
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hTraceZero : (Xᴴ * X).trace = 0 := by
    apply Complex.ext
    · rw [← hTrace]; exact hZero
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).2.symm
  have hX : A * Bᴴ = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hTraceZero
  calc
    K * T = Aᴴ * (A * Bᴴ) * B := by rw [hA, hB]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, mul_zero, zero_mul]

private theorem psd_kronecker {a b : Type*} [Fintype a] [Fintype b]
    {A : Matrix a a ℂ} {B : Matrix b b ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  classical
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨D, hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change A = Cᴴ * C at hC
  change B = Dᴴ * D at hD
  rw [hC, hD, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The left reference density's support, tensored with the whole right
factor, lies in the kernel of a positive cap operator with zero expectation. -/
theorem cap_mul_kronecker_densityLeft_eq_zero {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (K : Matrix (a × b) (a × b) ℂ) (ρ : Matrix a a ℂ) (hK : K.PosSemidef) (hρ : ρ.PosSemidef)
    (hZero : (K * (ρ ⊗ₖ (1 : Matrix b b ℂ))).trace.re = 0) :
    K * (ρ ⊗ₖ (1 : Matrix b b ℂ)) = 0 :=
  psd_mul_eq_zero_of_re_trace_mul_eq_zero K _ hK (psd_kronecker hρ Matrix.PosSemidef.one) hZero

/-- The corresponding support statement for the right reference density. -/
theorem cap_mul_kronecker_densityRight_eq_zero {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (K : Matrix (a × b) (a × b) ℂ) (ρ : Matrix b b ℂ) (hK : K.PosSemidef) (hρ : ρ.PosSemidef)
    (hZero : (K * ((1 : Matrix a a ℂ) ⊗ₖ ρ)).trace.re = 0) :
    K * ((1 : Matrix a a ℂ) ⊗ₖ ρ) = 0 :=
  psd_mul_eq_zero_of_re_trace_mul_eq_zero K _ hK (psd_kronecker Matrix.PosSemidef.one hρ) hZero

/-- A vector with vanishing real expectation of a positive cap compression
belongs to its kernel. -/
theorem cap_mulVec_eq_zero_of_re_expectation_zero {n : Type*} [Fintype n]
    (K : Matrix n n ℂ) (z : n → ℂ) (hK : K.PosSemidef)
    (hZero : (star z ⬝ᵥ K *ᵥ z).re = 0) : K *ᵥ z = 0 := by
  apply (hK.dotProduct_mulVec_zero_iff z).mp
  exact Complex.ext hZero (hK.isHermitian.im_star_dotProduct_mulVec_self z)

private theorem trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hZero : (A * B).trace.re = 0) : (A * B).trace = 0 := by
  have hStar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  exact Complex.ext hZero (Complex.conj_eq_iff_im.mp hStar)

/-- In a positive sum of tensor moment components, a zero mean of one factor
in every summand implies annihilation on the tensor product of the reference supports.
Either reference matrix may be the identity. -/
theorem cap_tensorMomentSum_annihilates_kronecker_of_zero_mixedMeans
    {a b ι : Type*} [Fintype a] [Fintype b] [Fintype ι]
    (A : ι → Matrix a a ℂ) (B : ι → Matrix b b ℂ) (c : ι → ℝ)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (ρ : Matrix a a ℂ) (τ : Matrix b b ℂ) (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef)
    (hZero : ∀ i, (A i * ρ).trace.re = 0 ∨ (B i * τ).trace.re = 0)
    (hK : (∑ i, c i • (A i ⊗ₖ B i)).PosSemidef) :
    (∑ i, c i • (A i ⊗ₖ B i)) * (ρ ⊗ₖ τ) = 0 := by
  apply psd_mul_eq_zero_of_re_trace_mul_eq_zero _ _ hK (psd_kronecker hρ hτ)
  simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_eq_zero
  intro i _
  have hTrace : (A i * ρ).trace * (B i * τ).trace = 0 := by
    rcases hZero i with h | h
    · rw [trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hA i) hρ.isHermitian h, zero_mul]
    · rw [trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hB i) hτ.isHermitian h, mul_zero]
  rw [smul_mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_kronecker,
    hTrace, smul_zero, Complex.zero_re]

end Isomerization
