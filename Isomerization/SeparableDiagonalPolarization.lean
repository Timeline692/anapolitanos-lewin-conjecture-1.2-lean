import Isomerization.OctupoleDipoleAngularTensor
import Isomerization.GroundQuarticDirectionPolynomial

open scoped BigOperators ComplexConjugate Matrix

noncomputable section
namespace Isomerization

/-- The diagonal complex matrix expectation of a coefficient vector. -/
def coefficientDiagonalExpectation {a : Type*} [Fintype a]
    (z : a → ℂ) (A : Matrix a a ℂ) : ℂ :=
  ∑ ij : a × a, conj (z ij.1) * A ij.1 ij.2 * z ij.2

private def coefficientPolarizationVector {a : Type*} (x y : a → ℂ) : Fin 4 → (a → ℂ) :=
  ![x + y, x - y, x + Complex.I • y, x - Complex.I • y]

private def coefficientPolarizationWeight : Fin 4 → ℂ := ![1 / 4, -1 / 4, -Complex.I / 4, Complex.I / 4]

private theorem coefficient_pair_polarization {a : Type*} (x y : a → ℂ) (i j : a) :
    conj (x i) * y j = ∑ l : Fin 4, coefficientPolarizationWeight l *
      (conj (coefficientPolarizationVector x y l i) * coefficientPolarizationVector x y l j) := by
  rw [Fin.sum_univ_four]
  change conj (x i) * y j =
    (1 / 4) * (conj ((x + y) i) * (x + y) j) +
    (-1 / 4) * (conj ((x - y) i) * (x - y) j) +
    (-Complex.I / 4) * (conj ((x + Complex.I • y) i) * (x + Complex.I • y) j) +
    (Complex.I / 4) * (conj ((x - Complex.I • y) i) * (x - Complex.I • y) j)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq]; ring

open private sum_conj_single_mul_single from Isomerization.GroundQuarticDirectionPolynomial in
private theorem matrix_entry_eq_polarization {a : Type*} [Fintype a] [DecidableEq a]
    (A : Matrix a a ℂ) (i j : a) :
    A i j = ∑ l, coefficientPolarizationWeight l *
      coefficientDiagonalExpectation (coefficientPolarizationVector (Pi.single i 1) (Pi.single j 1) l) A := by
  let x : a → ℂ := Pi.single i 1
  let y : a → ℂ := Pi.single j 1
  refine (sum_conj_single_mul_single A i j).symm.trans ?_
  simp only [coefficientDiagonalExpectation, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (a × a)))]
  apply Finset.sum_congr rfl
  intro pq _
  change conj (x pq.1) * A pq.1 pq.2 * y pq.2 =
    ∑ l, coefficientPolarizationWeight l *
      (conj (coefficientPolarizationVector x y l pq.1) * A pq.1 pq.2 * coefficientPolarizationVector x y l pq.2)
  calc
    _ = (conj (x pq.1) * y pq.2) * A pq.1 pq.2 := by ring
    _ = _ := by
      rw [coefficient_pair_polarization x y pq.1 pq.2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring

/-- A joint diagonal expectation is a finite complex linear combination
of product diagonal expectations, with weights and vectors independent
of the two tested matrices. -/
theorem exists_finite_separable_diagonal_expansion
    {a b : Type*} [Fintype a] [Fintype b] (ψ : a × b → ℂ) :
    ∃ (c : (((a × b) × (a × b)) × Fin 4 × Fin 4) → ℂ)
      (z : (((a × b) × (a × b)) × Fin 4 × Fin 4) → a → ℂ)
      (w : (((a × b) × (a × b)) × Fin 4 × Fin 4) → b → ℂ),
      ∀ (A : Matrix a a ℂ) (B : Matrix b b ℂ),
        jointCompressedMomentExpectation ψ A B =
          ∑ l, c l * (coefficientDiagonalExpectation (z l) A * coefficientDiagonalExpectation (w l) B) := by
  classical
  let K := ((a × b) × (a × b)) × Fin 4 × Fin 4
  let c (l : K) := conj (ψ l.1.1) * ψ l.1.2 *
    coefficientPolarizationWeight l.2.1 * coefficientPolarizationWeight l.2.2
  let z (l : K) := coefficientPolarizationVector (Pi.single l.1.1.1 1) (Pi.single l.1.2.1 1) l.2.1
  let w (l : K) := coefficientPolarizationVector (Pi.single l.1.1.2 1) (Pi.single l.1.2.2 1) l.2.2
  refine ⟨c, z, w, fun A B => ?_⟩
  rw [jointCompressedMomentExpectation_apply,
    Fintype.sum_prod_type (fun l : K => c l *
      (coefficientDiagonalExpectation (z l) A * coefficientDiagonalExpectation (w l) B))]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Fintype.sum_prod_type (fun l : Fin 4 × Fin 4 => c (ij, l) *
    (coefficientDiagonalExpectation (z (ij, l)) A * coefficientDiagonalExpectation (w (ij, l)) B))]
  rw [matrix_entry_eq_polarization A ij.1.1 ij.2.1, matrix_entry_eq_polarization B ij.1.2 ij.2.2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [c, z, w]
  ring

end Isomerization
