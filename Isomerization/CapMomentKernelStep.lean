import Isomerization.CapNullConeFactor
import Isomerization.CapNullConeMomentFaithfulness
import Mathlib.Analysis.Matrix

open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder Kronecker

namespace Isomerization

private theorem analyticOnNhd_finThreeCoordinate (i : Fin 3) :
    AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => z i) univ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticOnNhd univ

private theorem analyticOnNhd_linearMatrixMoment {a : Type*}
    (A : Fin 3 → Matrix a a ℂ) (p q : a) :
    AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => (∑ i, z i • A i) p q) univ := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.univ.analyticOnNhd_fun_sum fun i _ => (analyticOnNhd_finThreeCoordinate i).mul analyticOnNhd_const

private theorem analyticOnNhd_quadraticMatrixMoment {a : Type*}
    (A : Fin 3 → Fin 3 → Matrix a a ℂ) (p q : a) :
    AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => (∑ i, ∑ j, (z i * z j) • A i j) p q) univ := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.univ.analyticOnNhd_fun_sum fun i _ => Finset.univ.analyticOnNhd_fun_sum fun j _ =>
    ((analyticOnNhd_finThreeCoordinate i).mul (analyticOnNhd_finThreeCoordinate j)).mul analyticOnNhd_const

/-- Cancel a Hermitian pencil with a positive definite real combination and
recover the action of the analytic first factor on every tensor slice. -/
theorem capMoment_slices_eq_zero_on_complexNullCone
    {a b : Type*} [Fintype a] [Fintype b]
    (A : (Fin 3 → ℂ) → Matrix a a ℂ) (hA : ∀ p q, AnalyticOnNhd ℂ (fun z => A z p q) univ)
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef) (v : a × b → ℂ)
    (hZero : ∀ z ∈ complexNullCone, (A z ⊗ₖ B z) *ᵥ v = 0) :
    ∀ j : b, ∀ z ∈ complexNullCone, A z *ᵥ (fun p => v (p, j)) = 0 := by
  classical
  obtain ⟨z₀, hz₀, hDet⟩ := exists_complexNullCone_invertible_of_real_pencil_posDef B hB d hd
  have hCancel := kronecker_mulVec_one_eq_zero_on_complexNullCone A B hA
    B.continuous_of_finiteDimensional v hz₀ hDet hZero
  exact fun j z hz => (kronecker_one_mulVec_eq_zero_iff (A z) v).mp (hCancel z hz) j

/-- A tensor product with a Hermitian pencil admitting a positive definite real
combination detects every linear moment coefficient on each slice of a fixed vector. -/
theorem linearMoment_kronecker_pencil_annihilates_slices
    {a b : Type*} [Fintype a] [Fintype b]
    (A : Fin 3 → Matrix a a ℂ) (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef) (v : a × b → ℂ)
    (hZero : ∀ z ∈ complexNullCone, ((∑ i, z i • A i) ⊗ₖ B z) *ᵥ v = 0) :
    ∀ i j, A i *ᵥ (fun p => v (p, j)) = 0 := by
  intro i j
  have h := capMoment_slices_eq_zero_on_complexNullCone (fun z => ∑ i, z i • A i)
    (analyticOnNhd_linearMatrixMoment A) B hB d hd v hZero
  exact linearMoment_mulVec_eq_zero_of_complexNullCone A (fun p => v (p, j)) (h j) i

/-- The same tensor test detects all coefficients of a symmetric traceless
quadratic moment on each slice of a fixed vector. -/
theorem quadraticMoment_kronecker_pencil_annihilates_slices
    {a b : Type*} [Fintype a] [Fintype b]
    (A : Fin 3 → Fin 3 → Matrix a a ℂ) (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef) (v : a × b → ℂ)
    (hZero : ∀ z ∈ complexNullCone, ((∑ i, ∑ j, (z i * z j) • A i j) ⊗ₖ B z) *ᵥ v = 0) :
    ∀ i j k, A i j *ᵥ (fun p => v (p, k)) = 0 := by
  intro i j k
  have h := capMoment_slices_eq_zero_on_complexNullCone (fun z => ∑ i, ∑ j, (z i * z j) • A i j)
    (analyticOnNhd_quadraticMatrixMoment A) B hB d hd v hZero
  exact quadraticMoment_mulVec_eq_zero_of_complexNullCone A (fun p => v (p, k)) hSym hTrace (h k) i j

/-- In the density-range identity, a single nonzero value of the continuous
second matrix factor suffices to cancel that factor on the null cone. -/
theorem matrixMoment_mul_density_eq_zero_on_complexNullCone
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : (Fin 3 → ℂ) → Matrix a a ℂ) (hA : ∀ p q, AnalyticOnNhd ℂ (fun z => A z p q) univ)
    (B : (Fin 3 → ℂ) → Matrix b b ℂ) (hB : Continuous B)
    (hNonzero : ∃ z ∈ complexNullCone, B z ≠ 0) (ρ : Matrix a a ℂ)
    (hZero : ∀ z ∈ complexNullCone, (A z ⊗ₖ B z) * (ρ ⊗ₖ (1 : Matrix b b ℂ)) = 0) :
    ∀ z ∈ complexNullCone, A z * ρ = 0 := by
  obtain ⟨z₀, hz₀, hB0⟩ := hNonzero
  obtain ⟨i, j, hij⟩ : ∃ i j, B z₀ i j ≠ 0 := by
    by_contra! h
    exact hB0 (Matrix.ext h)
  have hEntryCont : Continuous (fun z => B z i j) := (continuous_apply_apply i j).comp hB
  intro z hz
  ext p q
  have hProduct : AnalyticOnNhd ℂ (fun w => (A w * ρ) p q) univ := by
    simp only [Matrix.mul_apply]
    exact Finset.univ.analyticOnNhd_fun_sum fun k _ => (hA p k).mul analyticOnNhd_const
  refine eq_zero_on_complexNullCone_of_nonzero_test hEntryCont hProduct hz₀ hij ?_ z hz
  intro w hw hEntry
  have hTensor : (A w * ρ) ⊗ₖ B w = 0 := by
    rw [← Matrix.mul_one (B w), Matrix.mul_kronecker_mul]
    exact hZero w hw
  have hScalar : (A w * ρ) p q * B w i j = 0 :=
    congrArg (fun M : Matrix (a × b) (a × b) ℂ => M (p, i) (q, j)) hTensor
  exact (mul_eq_zero.mp hScalar).resolve_right hEntry

/-- A linear moment tensor annihilating the reference density range on the
null cone has each coefficient annihilating that range. -/
theorem linearMoment_kronecker_annihilates_density_range
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Fin 3 → Matrix a a ℂ) (B : (Fin 3 → ℂ) → Matrix b b ℂ) (hB : Continuous B)
    (hNonzero : ∃ z ∈ complexNullCone, B z ≠ 0) (ρ : Matrix a a ℂ)
    (hZero : ∀ z ∈ complexNullCone, ((∑ i, z i • A i) ⊗ₖ B z) * (ρ ⊗ₖ (1 : Matrix b b ℂ)) = 0) :
    ∀ i, A i * ρ = 0 :=
  linearMoment_mul_eq_zero_of_complexNullCone A ρ
    (matrixMoment_mul_density_eq_zero_on_complexNullCone (fun z => ∑ i, z i • A i)
      (analyticOnNhd_linearMatrixMoment A) B hB hNonzero ρ hZero)

/-- A symmetric traceless quadratic moment tensor annihilating the reference
density range on the null cone has each coefficient annihilating that range. -/
theorem quadraticMoment_kronecker_annihilates_density_range
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Fin 3 → Fin 3 → Matrix a a ℂ) (hSym : ∀ i j, A i j = A j i) (hTrace : ∑ i, A i i = 0)
    (B : (Fin 3 → ℂ) → Matrix b b ℂ) (hB : Continuous B)
    (hNonzero : ∃ z ∈ complexNullCone, B z ≠ 0) (ρ : Matrix a a ℂ)
    (hZero : ∀ z ∈ complexNullCone,
      ((∑ i, ∑ j, (z i * z j) • A i j) ⊗ₖ B z) * (ρ ⊗ₖ (1 : Matrix b b ℂ)) = 0) :
    ∀ i j, A i j * ρ = 0 :=
  quadraticMoment_mul_eq_zero_of_complexNullCone A ρ hSym hTrace
    (matrixMoment_mul_density_eq_zero_on_complexNullCone (fun z => ∑ i, ∑ j, (z i * z j) • A i j)
      (analyticOnNhd_quadraticMatrixMoment A) B hB hNonzero ρ hZero)

end Isomerization
