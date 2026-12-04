import Isomerization.GroundCoulombNullIntegration
import Mathlib.LinearAlgebra.Matrix.Kronecker

open scoped BigOperators ComplexConjugate Matrix Kronecker

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5000000 in
/-- For two neutral fragments, the integrated second coefficient on the
complex null cone is minus three times the product dipole pencil.
The vectors in the product coefficient basis need not be separable. -/
theorem bodyFrameComplexCoulombCoefficient_two_of_ground_eq_kroneckerDipoles
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (z w : a × b → ℂ) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U e 1 u
    let B := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V e 1 v
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V (fun i : a × b => u i.1)
      (fun i : a × b => v i.2) z w e 2 = (-3 : ℂ) * (star z ⬝ᵥ (A ⊗ₖ B) *ᵥ w) := by
  intro A B
  let L (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U e d u
  let R (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V e d v
  have hL : L 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν false Z₁ U e u hN₁
  have hR : R 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν true Z₂ V e v hN₂
  have hRaw := bodyFrameComplexCoulombCoefficient_of_ground_eq_axialMatrices
    m ν Z₁ Z₂ S U V (fun i : a × b => u i.1) (fun i : a × b => v i.2) z w 2 e he
      h₁ h₂ hN₁.le hN₂.le (fun i => hu i.1) (fun i => hv i.2)
  have hExact :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V (fun i : a × b => u i.1)
        (fun i : a × b => v i.2) z w e 2 =
      (3 / 2 : ℂ) * ∑ d ∈ Finset.range 3, ((-1 : ℂ) ^ d * ((2 : ℕ).choose d : ℂ)) *
        ∑ ij : (a × b) × (a × b), conj (z ij.1) * L d ij.1.1 ij.2.1 *
          w ij.2 * R (2 - d) ij.1.2 ij.2.2 := hRaw
  rw [hExact, Finset.sum_eq_single 1]
  · norm_num [Nat.choose]
    change ((3 / 2 : ℂ) * (2 * ∑ ij : (a × b) × (a × b),
      conj (z ij.1) * A ij.1.1 ij.2.1 * w ij.2 * B ij.1.2 ij.2.2)) = _
    have hPair :
        (∑ ij : (a × b) × (a × b), conj (z ij.1) * A ij.1.1 ij.2.1 * w ij.2 * B ij.1.2 ij.2.2) =
        star z ⬝ᵥ (A ⊗ₖ B) *ᵥ w := by
      simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply,
        Pi.star_apply, Complex.star_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
    rw [hPair]
    ring
  · intro d hd hne
    have hCases : d = 0 ∨ d = 2 := by have := Finset.mem_range.mp hd; omega
    rcases hCases with rfl | rfl
    · simp only [hL, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
    · simp only [Nat.sub_self, hR, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
  · simp

end Isomerization
