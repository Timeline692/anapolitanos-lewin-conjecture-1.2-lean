import Isomerization.GroundCapDipoleSeparation
import Isomerization.GroundComplexCoulombMatrixNullCone
import Isomerization.GroundCrossFamilyHarmonicPolarization

open MvPolynomial Matrix
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

section

variable {n : ℕ} {a b j : Type*} [Fintype a] [Fintype b] [Fintype j]
  [DecidableEq a] [DecidableEq b] [DecidableEq j]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : a → sobolevGraphClosure S.card) (u' : j → sobolevGraphClosure S.card)
  (v : b → sobolevGraphClosure (n - S.card))
  (W : Matrix a j ℂ) (hW : ∀ q, u' q = ∑ i, W i q • u i)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

local notation "X" => (W ⊗ₖ (1 : Matrix b b ℂ))

include hW h₁ h₂ hNe₁ hNe₂ hu hu' hv in
set_option maxHeartbeats 10500000 in
/-- Compressing the left basis takes the congruence of the exact
physical complex Coulomb matrix on the null cone. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_left_basisCombination
    (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let M := (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) k).map (eval e)
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : j × b => u' p.1) (fun p : j × b => v p.2) k).map (eval e) = Xᴴ * M * X := by
  intro M
  dsimp only [M]
  rw [eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u' v
    h₁ h₂ hNe₁ hNe₂ hu' hv k e he,
    eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u v
    h₁ h₂ hNe₁ hNe₂ hu hv k e he]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [bodyFrameComplexAxialGroundMatrix_basisCombination m ν false Z₁ U u u' W hW h₁ hNe₁ hu]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

include hW h₁ h₂ hNe₁ hNe₂ hu hu' hv in
set_option maxHeartbeats 9000000 in
/-- The exact diagonal in the compressed product family equals the
ambient diagonal of the embedded coefficient on the complex null cone. -/
theorem bodyFrameComplexCoulombCoefficient_eq_of_left_basisCombination
    (z : j × b → ℂ) (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V
      (fun p : j × b => u' p.1) (fun p : j × b => v p.2) z z e k =
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) (X *ᵥ z) (X *ᵥ z) e k := by
  rw [← bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V
    (fun p : j × b => u' p.1) (fun p : j × b => v p.2) h₁ h₂ hNe₁ hNe₂
    (fun p => hu' p.1) (fun p => hv p.2),
    ← bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V
    (fun p : a × b => u p.1) (fun p : a × b => v p.2) h₁ h₂ hNe₁ hNe₂
    (fun p => hu p.1) (fun p => hv p.2),
    eval_bodyFrameGroundComplexCoulombMatrix_left_basisCombination m ν Z₁ Z₂ S U V
      u u' v W hW h₁ h₂ hNe₁ hNe₂ hu hu' hv k e he,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

include hW h₁ h₂ hNe₁ hNe₂ hu hu' hv in
set_option maxHeartbeats 9000000 in
/-- A vector in the compressed product family and its embedding into
the ambient product family have the same physical real diagonal coefficient. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_of_left_basisCombination
    (z : j × b → ℂ) (k : Fin 6) (e : Spatial) (he : ‖e‖ = 1) :
    let ZA := rotateConfiguration (nuclearFragment m ν false) U Z₁
    let ZB := rotateConfiguration (nuclearFragment m ν true) V Z₂
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun p : j × b => rotateClosedForm S.card U (u' p.1))
      (fun p : j × b => rotateClosedForm (n - S.card) V (v p.2)) z z e k).re =
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun p : a × b => rotateClosedForm S.card U (u p.1))
      (fun p : a × b => rotateClosedForm (n - S.card) V (v p.2)) (X *ᵥ z) (X *ᵥ z) e k).re :=
  bodyFrameMultipoleMatrixCoefficient_real_eq_of_nullCone_diagonal_eq m ν Z₁ Z₂ S U V
    (fun p : j × b => u' p.1) (fun p : j × b => v p.2)
    (fun p : a × b => u p.1) (fun p : a × b => v p.2)
    z (X *ᵥ z) k h₁ h₂ hNe₁ hNe₂ (fun p => hu' p.1) (fun p => hv p.2)
    (fun p => hu p.1) (fun p => hv p.2)
    (bodyFrameComplexCoulombCoefficient_eq_of_left_basisCombination m ν Z₁ Z₂ S U V
      u u' v W hW h₁ h₂ hNe₁ hNe₂ hu hu' hv z k) e he

end

/-- An orthonormal left basis embedding preserves the norm of every
product coefficient vector. -/
theorem norm_toLp_leftKronecker_mulVec
    {a b j : Type*} [Fintype a] [Fintype b] [Fintype j] [DecidableEq b] [DecidableEq j]
    (W : Matrix a j ℂ) (hW : Wᴴ * W = 1) (z : j × b → ℂ) :
    ‖WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  let X := W ⊗ₖ (1 : Matrix b b ℂ)
  have hX : Xᴴ * X = 1 := by
    simp only [X, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hW, Matrix.one_mul, Matrix.one_kronecker_one]
  change ‖(WithLp.toLp 2 (X *ᵥ z) : EuclideanSpace ℂ (a × b))‖ =
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (j × b))‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
  have hInner : star (X *ᵥ z) ⬝ᵥ X *ᵥ z = star z ⬝ᵥ z := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]
  rw [dotProduct_comm (X *ᵥ z), dotProduct_comm z, hInner]

end Isomerization
