import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators Matrix Kronecker ComplexConjugate ComplexOrder

noncomputable section
namespace Isomerization

private theorem posDef_kronecker_complex {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a a ℂ) (B : Matrix b b ℂ) (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B).PosDef := by
  classical
  obtain ⟨P, hP, rfl⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hA
  obtain ⟨Q, hQ, rfl⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.mp hB
  apply Matrix.posDef_iff_eq_conjTranspose_mul_self.mpr
  refine ⟨P ⊗ₖ Q, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    rw [Matrix.isUnit_iff_isUnit_det] at hP hQ
    exact (hP.pow _).mul (hQ.pow _)
  · rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]

/-- A pair of positive definite compressed moment combinations gives a
strictly positive separated joint test on every nonzero product-space
vector, including an entangled vector. -/
theorem compressedMomentPair_real_test_pos {a b : Type*} [Fintype a] [Fintype b]
    (A : Matrix a a ℂ) (B : Matrix b b ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (z : a × b → ℂ) (hz : z ≠ 0) :
    0 < ∑ i : a × b, ∑ j : a × b,
      ((conj (z i) * A i.1 j.1 * z j).re * (B i.2 j.2).re -
        (conj (z i) * A i.1 j.1 * z j).im * (B i.2 j.2).im) := by
  have h := (posDef_kronecker_complex A B hA hB).re_dotProduct_pos hz
  change 0 < (star z ⬝ᵥ (A ⊗ₖ B) *ᵥ z).re at h
  refine h.trans_eq ?_
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hEntry : (A ⊗ₖ B) i j = A i.1 j.1 * B i.2 j.2 := rfl
  rw [hEntry]
  rw [← Complex.mul_re]
  congr 1
  change conj (z i) * (A i.1 j.1 * B i.2 j.2 * z j) = _
  ring

end Isomerization
