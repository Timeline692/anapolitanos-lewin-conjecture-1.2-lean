import Isomerization.ComplexNullCone
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped BigOperators Matrix ComplexOrder

namespace Isomerization

private theorem nullCone_one_t_zero (t : ℂ) (ht : t ^ 2 = -1) :
    ![1, t, 0] ∈ complexNullCone := by
  change ∑ i : Fin 3, (![1, t, 0] : Fin 3 → ℂ) i ^ 2 = 0
  simp [Fin.sum_univ_three, ht]

private theorem nullCone_one_zero_t (t : ℂ) (ht : t ^ 2 = -1) :
    ![1, 0, t] ∈ complexNullCone := by
  change ∑ i : Fin 3, (![1, 0, t] : Fin 3 → ℂ) i ^ 2 = 0
  simp [Fin.sum_univ_three, ht]

private theorem nullCone_zero_one_t (t : ℂ) (ht : t ^ 2 = -1) :
    ![0, 1, t] ∈ complexNullCone := by
  change ∑ i : Fin 3, (![0, 1, t] : Fin 3 → ℂ) i ^ 2 = 0
  simp [Fin.sum_univ_three, ht]

private theorem neg_I_sq : (-Complex.I) ^ 2 = -1 := by
  rw [neg_sq, Complex.I_sq]

/-- A linear form in three variables vanishing on the complex null cone
has zero coefficients. -/
theorem linearMoment_coeff_eq_zero_of_complexNullCone (a : Fin 3 → ℂ)
    (hZero : ∀ z ∈ complexNullCone, ∑ i, z i * a i = 0) : ∀ i, a i = 0 := by
  have hp : a 0 + Complex.I * a 1 = 0 := by
    simpa [Fin.sum_univ_three] using hZero _ (nullCone_one_t_zero Complex.I Complex.I_sq)
  have hm : a 0 + (-Complex.I) * a 1 = 0 := by
    simpa [Fin.sum_univ_three] using hZero _ (nullCone_one_t_zero (-Complex.I) neg_I_sq)
  have h0 : a 0 = 0 := by linear_combination (hp + hm) / 2
  have h1 : a 1 = 0 := (mul_eq_zero.mp (by simpa [h0] using hp)).resolve_left Complex.I_ne_zero
  have h2' : a 0 + Complex.I * a 2 = 0 := by
    simpa [Fin.sum_univ_three] using hZero _ (nullCone_one_zero_t Complex.I Complex.I_sq)
  have h2 : a 2 = 0 := (mul_eq_zero.mp (by simpa [h0] using h2')).resolve_left Complex.I_ne_zero
  intro i
  fin_cases i <;> assumption

private theorem equal_diagonal_and_zero_offDiagonal {x y w : ℂ}
    (h : ∀ t : ℂ, t ^ 2 = -1 → x - y + 2 * t * w = 0) : x = y ∧ w = 0 := by
  have hp := h Complex.I Complex.I_sq
  have hm := h (-Complex.I) neg_I_sq
  have hxy : x = y := by linear_combination (hp + hm) / 2
  have hw : 2 * Complex.I * w = 0 := by simpa [hxy] using hp
  exact ⟨hxy, (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)⟩

/-- A symmetric traceless quadratic form vanishing on the complex null cone
has zero coefficients. -/
theorem quadraticMoment_coeff_eq_zero_of_complexNullCone (a : Fin 3 → Fin 3 → ℂ)
    (hSym : ∀ i j, a i j = a j i) (hTrace : ∑ i, a i i = 0)
    (hZero : ∀ z ∈ complexNullCone, ∑ i, ∑ j, (z i * z j) * a i j = 0) :
    ∀ i j, a i j = 0 := by
  have h01 := equal_diagonal_and_zero_offDiagonal (x := a 0 0) (y := a 1 1) (w := a 0 1) fun t ht => by
    have hz := hZero _ (nullCone_one_t_zero t ht)
    simp [Fin.sum_univ_three, hSym 1 0, ← pow_two, ht] at hz
    linear_combination hz
  have h02 := equal_diagonal_and_zero_offDiagonal (x := a 0 0) (y := a 2 2) (w := a 0 2) fun t ht => by
    have hz := hZero _ (nullCone_one_zero_t t ht)
    simp [Fin.sum_univ_three, hSym 2 0, ← pow_two, ht] at hz
    linear_combination hz
  have h12 := equal_diagonal_and_zero_offDiagonal (x := a 1 1) (y := a 2 2) (w := a 1 2) fun t ht => by
    have hz := hZero _ (nullCone_zero_one_t t ht)
    simp [Fin.sum_univ_three, hSym 2 1, ← pow_two, ht] at hz
    linear_combination hz
  have hSum : a 0 0 + a 1 1 + a 2 2 = 0 := by simpa only [Fin.sum_univ_three] using hTrace
  have h00 : a 0 0 = 0 := by linear_combination (hSum + h01.1 + h02.1) / 3
  have h11 : a 1 1 = 0 := h01.1.symm.trans h00
  have h22 : a 2 2 = 0 := h02.1.symm.trans h00
  have h01zero := h01.2
  have h02zero := h02.2
  have h12zero := h12.2
  intro i j
  fin_cases i <;> fin_cases j <;> first | assumption | exact (hSym _ _).trans (by assumption)

/-- Coordinatewise extension of linear null-cone determination. -/
theorem vectorLinearMoment_coeff_eq_zero_of_complexNullCone {κ : Type*} (A : Fin 3 → κ → ℂ)
    (hZero : ∀ z ∈ complexNullCone, ∑ i, z i • A i = 0) : ∀ i, A i = 0 := by
  intro i
  funext k
  refine linearMoment_coeff_eq_zero_of_complexNullCone (fun j => A j k) (fun z hz => ?_) i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun (hZero z hz) k

/-- Coordinatewise extension of quadratic null-cone determination. -/
theorem vectorQuadraticMoment_coeff_eq_zero_of_complexNullCone {κ : Type*} (A : Fin 3 → Fin 3 → κ → ℂ)
    (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (hZero : ∀ z ∈ complexNullCone, ∑ i, ∑ j, (z i * z j) • A i j = 0) : ∀ i j, A i j = 0 := by
  intro i j
  funext k
  refine quadraticMoment_coeff_eq_zero_of_complexNullCone (fun p q => A p q k)
    (fun p q => congrFun (hSym p q) k) ?_ (fun z hz => ?_) i j
  · simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hTrace k
  · simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun (hZero z hz) k

/-- A vector annihilated by a matrix linear form on the null cone is
annihilated by each matrix coefficient. -/
theorem linearMoment_mulVec_eq_zero_of_complexNullCone {a b : Type*} [Fintype b]
    (A : Fin 3 → Matrix a b ℂ) (v : b → ℂ)
    (hZero : ∀ z ∈ complexNullCone, (∑ i, z i • A i) *ᵥ v = 0) : ∀ i, A i *ᵥ v = 0 := by
  apply vectorLinearMoment_coeff_eq_zero_of_complexNullCone (fun i => A i *ᵥ v)
  intro z hz
  simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using hZero z hz

/-- A vector annihilated by a symmetric traceless matrix quadratic form
on the null cone is annihilated by each matrix coefficient. -/
theorem quadraticMoment_mulVec_eq_zero_of_complexNullCone {a b : Type*} [Fintype b]
    (A : Fin 3 → Fin 3 → Matrix a b ℂ) (v : b → ℂ)
    (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (hZero : ∀ z ∈ complexNullCone, (∑ i, ∑ j, (z i * z j) • A i j) *ᵥ v = 0) :
    ∀ i j, A i j *ᵥ v = 0 := by
  apply vectorQuadraticMoment_coeff_eq_zero_of_complexNullCone (fun i j => A i j *ᵥ v)
  · exact fun i j => congrArg (fun M => M *ᵥ v) (hSym i j)
  · rw [← Matrix.sum_mulVec, hTrace, Matrix.zero_mulVec]
  · intro z hz
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using hZero z hz

/-- Annihilation of a matrix range by a linear form on the null cone
is inherited by every coefficient of the form. -/
theorem linearMoment_mul_eq_zero_of_complexNullCone {a b c : Type*} [Fintype b]
    (A : Fin 3 → Matrix a b ℂ) (T : Matrix b c ℂ)
    (hZero : ∀ z ∈ complexNullCone, (∑ i, z i • A i) * T = 0) : ∀ i, A i * T = 0 := by
  intro i
  ext p q
  have hColumn (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      (∑ i, z i • A i) *ᵥ (fun k => T k q) = 0 := by
    funext l
    exact congrArg (fun M : Matrix a c ℂ => M l q) (hZero z hz)
  exact congrFun (linearMoment_mulVec_eq_zero_of_complexNullCone A (fun k => T k q) hColumn i) p

/-- Annihilation of a matrix range by a symmetric traceless quadratic form
on the null cone is inherited by every coefficient of the form. -/
theorem quadraticMoment_mul_eq_zero_of_complexNullCone {a b c : Type*} [Fintype b]
    (A : Fin 3 → Fin 3 → Matrix a b ℂ) (T : Matrix b c ℂ)
    (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (hZero : ∀ z ∈ complexNullCone, (∑ i, ∑ j, (z i * z j) • A i j) * T = 0) :
    ∀ i j, A i j * T = 0 := by
  intro i j
  ext p q
  have hColumn (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      (∑ i, ∑ j, (z i * z j) • A i j) *ᵥ (fun k => T k q) = 0 := by
    funext l
    exact congrArg (fun M : Matrix a c ℂ => M l q) (hZero z hz)
  exact congrFun
    (quadraticMoment_mulVec_eq_zero_of_complexNullCone A (fun k => T k q) hSym hTrace hColumn i j) p

/-- A positive definite real combination of compressed symmetric traceless
quadrupole components forbids a common null-cone kernel vector. -/
theorem exists_complexNullCone_quadraticMoment_mulVec_ne_zero_of_posDef_test
    {a : Type*} [Fintype a] (A : Fin 3 → Fin 3 → Matrix a a ℂ) (c : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (hPos : (∑ i, ∑ j, c i j • A i j).PosDef) (v : a → ℂ) (hv : v ≠ 0) :
    ∃ z ∈ complexNullCone, (∑ i, ∑ j, (z i * z j) • A i j) *ᵥ v ≠ 0 := by
  by_contra! hZero
  have hEntries := quadraticMoment_mulVec_eq_zero_of_complexNullCone A v hSym hTrace hZero
  have hKernel : (∑ i, ∑ j, c i j • A i j) *ᵥ v = 0 := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hEntries, smul_zero, Finset.sum_const_zero]
  have h := hPos.re_dotProduct_pos hv
  rw [hKernel, dotProduct_zero] at h
  exact lt_irrefl (0 : ℝ) h

end Isomerization
