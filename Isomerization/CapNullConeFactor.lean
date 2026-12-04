import Isomerization.Bridge
import Isomerization.ComplexNullCone
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.Instances.Matrix

open Set Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace Isomerization

/-- A Hermitian complex pencil is nonsingular when its imaginary part is
positive definite. -/
theorem det_add_I_smul_ne_zero_of_posDef {b : Type*} [Fintype b] [DecidableEq b]
    (A B : Matrix b b ℂ) (hA : A.IsHermitian) (hB : B.PosDef) :
    (A + Complex.I • B).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective ⇑((A + Complex.I • B).mulVecLin)
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hK : (A + Complex.I • B) *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  by_contra hn
  have hIm : (star x ⬝ᵥ ((A + Complex.I • B) *ᵥ x)).im = 0 := by rw [hK, dotProduct_zero]; rfl
  have hAIm : (star x ⬝ᵥ A *ᵥ x).im = 0 := hA.im_star_dotProduct_mulVec_self x
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul] at hIm
  simp only [Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, hAIm] at hIm
  exact (hB.re_dotProduct_pos hn).ne' hIm

/-- Orthogonality and equal length make the Hermitian pencil invertible
at a point of the complex null cone. -/
theorem exists_complexNullCone_invertible_pencil {b : Type*} [Fintype b] [DecidableEq b]
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ) (x d : Fin 3 → ℝ)
    (hOrth : ∑ i, x i * d i = 0) (hLength : ∑ i, x i ^ 2 = ∑ i, d i ^ 2)
    (hx : (B (fun i => (x i : ℂ))).IsHermitian)
    (hd : (B (fun i => (d i : ℂ))).PosDef) :
    ∃ z ∈ complexNullCone, (B z).det ≠ 0 := by
  let X : Fin 3 → ℂ := fun i => x i
  let D : Fin 3 → ℂ := fun i => d i
  refine ⟨X + Complex.I • D, ?_, ?_⟩
  · exact orthogonalEqualLengthGivesNullPoint x d hOrth hLength
  · rw [map_add, map_smul]
    exact det_add_I_smul_ne_zero_of_posDef _ _ hx hd

private theorem exists_orthogonal_equal_square_sum (d : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, (∑ i, x i * d i) = 0 ∧ (∑ i, x i ^ 2) = ∑ i, d i ^ 2 := by
  let s := d 0 ^ 2 + d 1 ^ 2
  have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases hpos : 0 < s
  · let t := Real.sqrt ((∑ i, d i ^ 2) / s)
    have hd : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (d i))
    have ht : t ^ 2 * s = ∑ i, d i ^ 2 := by
      change (Real.sqrt ((∑ i, d i ^ 2) / s)) ^ 2 * s = _
      rw [Real.sq_sqrt (div_nonneg hd hs), div_mul_cancel₀ _ hpos.ne']
    refine ⟨![-t * d 1, t * d 0, 0], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change -t * d 1 * d 0 + t * d 0 * d 1 + 0 * d 2 = 0
      ring
    · rw [Fin.sum_univ_three]
      calc
        (-t * d 1) ^ 2 + (t * d 0) ^ 2 + 0 ^ 2 = t ^ 2 * s := by dsimp [s]; ring
        _ = ∑ i, d i ^ 2 := ht
  · have hz : d 0 ^ 2 + d 1 ^ 2 = 0 := le_antisymm (le_of_not_gt hpos) hs
    have h₀ : d 0 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hz, sq_nonneg (d 1)]) (sq_nonneg _))
    have h₁ : d 1 = 0 := sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hz, sq_nonneg (d 0)]) (sq_nonneg _))
    refine ⟨![d 2, 0, 0], ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      change d 2 * d 0 + 0 * d 1 + 0 * d 2 = 0
      simp [h₀]
    · simp only [Fin.sum_univ_three, h₀, h₁]
      change d 2 ^ 2 + 0 ^ 2 + 0 ^ 2 = 0 ^ 2 + 0 ^ 2 + d 2 ^ 2
      ring

/-- A positive real Hermitian combination of pencil components supplies
a nonzero determinant at a complex null direction. -/
theorem exists_complexNullCone_invertible_of_real_pencil_posDef
    {b : Type*} [Fintype b] [DecidableEq b]
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hReal : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef) :
    ∃ z ∈ complexNullCone, (B z).det ≠ 0 := by
  obtain ⟨x, hOrth, hLength⟩ := exists_orthogonal_equal_square_sum d
  exact exists_complexNullCone_invertible_pencil B x d hOrth hLength (hReal x) hd

/-- Cancel the second factor of a matrix tensor identity on the null cone.
Only one invertible pencil value is required. Analytic continuation extends
the identity after cancellation to the rest of the cone. -/
theorem kronecker_mulVec_one_eq_zero_on_complexNullCone
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : (Fin 3 → ℂ) → Matrix a a ℂ) (B : (Fin 3 → ℂ) → Matrix b b ℂ)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) univ) (hB : Continuous B)
    (v : a × b → ℂ) {z₀ : Fin 3 → ℂ} (hz₀ : z₀ ∈ complexNullCone)
    (hDet : (B z₀).det ≠ 0)
    (hZero : ∀ z ∈ complexNullCone, (A z ⊗ₖ B z) *ᵥ v = 0) :
    ∀ z ∈ complexNullCone, (A z ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v = 0 := by
  have ha : AnalyticOnNhd ℂ (fun z => (A z ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v) univ := by
    apply analyticOnNhd_pi_iff.2
    intro i
    change AnalyticOnNhd ℂ (fun z => ∑ j : a × b,
      (A z i.1 j.1 * (1 : Matrix b b ℂ) i.2 j.2) * v j) univ
    exact Finset.univ.analyticOnNhd_fun_sum fun j _ =>
      ((hA i.1 j.1).mul analyticOnNhd_const).mul analyticOnNhd_const
  refine eq_zero_on_complexNullCone_of_nonzero_test hB.matrix_det ha
    hz₀ hDet ?_
  intro z hz hn
  have hBInv : (B z)⁻¹ * B z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)
  have hComp : (((1 : Matrix a a ℂ) ⊗ₖ (B z)⁻¹) * (A z ⊗ₖ B z)) =
      A z ⊗ₖ (1 : Matrix b b ℂ) := by
    rw [← mul_kronecker_mul, one_mul, hBInv]
  rw [← hComp, ← mulVec_mulVec, hZero z hz, mulVec_zero]

/-- In a tensor product basis, annihilation by the first factor is exactly
annihilation of every coefficient with the second index fixed. -/
theorem kronecker_one_mulVec_eq_zero_iff
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : Matrix a a ℂ) (v : a × b → ℂ) :
    (A ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v = 0 ↔
      ∀ j : b, A *ᵥ (fun i => v (i, j)) = 0 := by
  have hEntry (i : a) (j : b) :
      ((A ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ v) (i, j) =
        (A *ᵥ (fun k => v (k, j))) i := by
    change (∑ k : a × b, (A i k.1 * (1 : Matrix b b ℂ) j k.2) * v k) =
      ∑ k : a, A i k * v (k, j)
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.one_apply, mul_ite, ite_mul]
  constructor
  · intro h j
    funext i
    rw [← hEntry, h]
    rfl
  · intro h
    funext p
    rcases p with ⟨i, j⟩
    rw [hEntry, h]
    rfl

end Isomerization
