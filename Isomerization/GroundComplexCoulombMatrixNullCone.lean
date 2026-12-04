import Isomerization.GroundComplexCoulombDirectionMatrix
import Isomerization.GroundQuarticDirectionPolynomial

open MvPolynomial
open scoped BigOperators ComplexConjugate Matrix Kronecker

noncomputable section
namespace Isomerization

open private sum_conj_single_mul_single from Isomerization.GroundQuarticDirectionPolynomial in
set_option maxHeartbeats 10000000 in
/-- In a product ground basis, evaluation on the complex null cone writes
the complete physical multipole operator as the sum of its axial bidegrees. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let A (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U e d u
    let B (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V e d v
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun i : a × b => u i.1) (fun i : a × b => v i.2) k).map (eval e) =
      coulombNullConeFactor k • ∑ d ∈ Finset.range (k.val + 1),
        ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) • (A d ⊗ₖ B (k.val - d)) := by
  intro A B
  let f (i : a × b) := u i.1
  let g (i : a × b) := v i.2
  refine Matrix.ext fun i j => ?_
  have hRaw := bodyFrameComplexCoulombCoefficient_of_ground_eq_axialMatrices m ν Z₁ Z₂ S U V f g
    (Pi.single i 1) (Pi.single j 1) k e he h₁ h₂ hN₁ hN₂ (fun i => hu i.1) (fun i => hv i.2)
  change (bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V f g
    (Pi.single i 1) (Pi.single j 1) k).eval e = _
  rw [eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V f g
    h₁ h₂ hN₁ hN₂ (fun i => hu i.1) (fun i => hv i.2), hRaw]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun d _ => congrArg (((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) * ·) ?_
  let M := A d ⊗ₖ B (k.val - d)
  refine Eq.trans ?_ (sum_conj_single_mul_single M i j)
  refine Finset.sum_congr rfl fun ij _ => ?_
  change conj ((Pi.single i (1 : ℂ) : a × b → ℂ) ij.1) *
    A d ij.1.1 ij.2.1 * (Pi.single j (1 : ℂ) : a × b → ℂ) ij.2 * B (k.val - d) ij.1.2 ij.2.2 = _
  simp only [M, Matrix.kroneckerMap_apply]
  ring

set_option maxHeartbeats 7000000 in
/-- If the lower left moments are compressed to zero, the leading
coefficient on the null cone contains one left moment and one dipole. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_eq_pure_rightDipole
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (hk : 1 ≤ k.val) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let A (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U e d u
    let B (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V e d v
    (∀ d < k.val - 1, A d = 0) →
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun i : a × b => u i.1) (fun i : a × b => v i.2) k).map (eval e) =
      (coulombNullConeFactor k * ((-1 : ℂ) ^ (k.val - 1) * (k.val.choose (k.val - 1) : ℂ))) •
        (A (k.val - 1) ⊗ₖ B 1) := by
  intro A B hLow
  have hB : B 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν true Z₂ V e v hN₂
  have hRaw := eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u v
    h₁ h₂ hN₁ hN₂.le hu hv k e he
  change _ = coulombNullConeFactor k • ∑ d ∈ Finset.range (k.val + 1),
    ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) • (A d ⊗ₖ B (k.val - d)) at hRaw
  rw [hRaw, Finset.sum_eq_single (k.val - 1)]
  · rw [show k.val - (k.val - 1) = 1 by omega, smul_smul]
  · intro d hd hne
    rcases lt_trichotomy d (k.val - 1) with hlt | h | hgt
    · rw [hLow d hlt, Matrix.zero_kronecker, smul_zero]
    · exact (hne h).elim
    · have hmem := Finset.mem_range.mp hd
      have hd' : d = k.val := by omega
      rw [hd', Nat.sub_self, hB, Matrix.kronecker_zero, smul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

end Isomerization
