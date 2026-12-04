import Isomerization.GroundComplexCoulombMatrixNullCone
import Isomerization.GroundDiagonalHarmonicPolarization
import Isomerization.GroundCapLowerAxialMatrices

open MvPolynomial
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

set_option maxRecDepth 11500 in
set_option maxHeartbeats 11000000 in
/-- If all left moment operators below a given degree vanish on the null
cone, the actual neutral product-ground expectation at that degree
vanishes in every physical direction and every pair of rigid frames. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices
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
    (k : Fin 6) (z : a × b → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (hLow : ∀ d ∈ complexNullCone, ∀ j < k.val, bodyFrameComplexAxialGroundMatrix m ν false
      Z₁ (LinearIsometryEquiv.refl ℝ Spatial) d j u = 0) :
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U Z₁)
      (rotateConfiguration (nuclearFragment m ν true) V Z₂) S
      (fun i : a × b => rotateClosedForm S.card U (u i.1))
      (fun i : a × b => rotateClosedForm (n - S.card) V (v i.2)) z z e k).re = 0 := by
  let f (i : a × b) := u i.1
  let g (i : a × b) := v i.2
  have hF (i : a × b) := hu i.1
  have hG (i : a × b) := hv i.2
  let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V f g k
  have hK (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) : K.map (eval d) = 0 := by
    let A (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U d j u
    let B (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V d j v
    have hA (j : ℕ) (hj : j < k.val) : A j = 0 := by
      change bodyFrameComplexAxialGroundMatrix m ν false Z₁ U d j u = 0
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation]
      exact hLow _ ((complexSpatialDualRotation_mem_complexNullCone_iff U d).2 hd) j hj
    have hB : B 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν true Z₂ V d v hN₂
    have hRaw := eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u v
      h₁ h₂ hN₁ hN₂.le hu hv k d hd
    change K.map (eval d) = coulombNullConeFactor k • ∑ j ∈ Finset.range (k.val + 1),
      ((-1 : ℂ) ^ j * (k.val.choose j : ℂ)) • (A j ⊗ₖ B (k.val - j)) at hRaw
    rw [hRaw, Finset.sum_eq_zero, smul_zero]
    intro j hj
    have hj' : j ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases lt_or_eq_of_le hj' with hlt | rfl
    · rw [hA j hlt, Matrix.zero_kronecker, smul_zero]
    · rw [Nat.sub_self, hB, Matrix.kronecker_zero, smul_zero]
  have hNull (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V f g z z d k = 0 := by
    have h := bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V f g h₁ h₂ hN₁ hN₂.le
      hF hG z z k d
    change star z ⬝ᵥ (K.map (eval d)) *ᵥ z = _ at h
    rw [hK d hd, Matrix.zero_mulVec, dotProduct_zero] at h
    exact h.symm
  have h := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
    m ν Z₁ Z₂ S U V f g z (fun _ : Fin 0 => z) (fun _ : Fin 0 => 0) k h₁ h₂ hN₁ hN₂.le hF hG
    (fun d hd => by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hNull d hd) e he
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h

end Isomerization
