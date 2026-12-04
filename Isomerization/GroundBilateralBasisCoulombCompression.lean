import Isomerization.GroundLeftBasisCoulombCompression

open MvPolynomial Matrix
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option warningAsError true
namespace Isomerization

section

variable {n : ℕ} {a b j l : Type*} [Fintype a] [Fintype b] [Fintype j] [Fintype l]
  [DecidableEq a] [DecidableEq b] [DecidableEq j] [DecidableEq l]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
  (u' : j → sobolevGraphClosure S.card) (v' : l → sobolevGraphClosure (n - S.card))
  (W : Matrix a j ℂ) (X : Matrix b l ℂ)
  (hW : ∀ p, u' p = ∑ i, W i p • u i) (hX : ∀ q, v' q = ∑ i, X i q • v i)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
  (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
  (hv' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v' i))

local notation "T" => (W ⊗ₖ X)

include hW hX h₁ h₂ hNe₁ hNe₂ hu hv hu' hv' in
set_option maxHeartbeats 12500000 in
/-- On the null cone, two independent ground-family basis changes
compress the physical Coulomb matrix by the Kronecker embedding. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_bilateral_basisCombination
    (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let M := (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) k).map (eval e)
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : j × l => u' p.1) (fun p : j × l => v' p.2) k).map (eval e) = Tᴴ * M * T := by
  intro M
  dsimp only [M]
  rw [eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u' v'
    h₁ h₂ hNe₁ hNe₂ hu' hv' k e he,
    eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u v
    h₁ h₂ hNe₁ hNe₂ hu hv k e he]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  rw [bodyFrameComplexAxialGroundMatrix_basisCombination m ν false Z₁ U u u' W hW h₁ hNe₁ hu,
    bodyFrameComplexAxialGroundMatrix_basisCombination m ν true Z₂ V v v' X hX h₂ hNe₂ hv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

include hW hX h₁ h₂ hNe₁ hNe₂ hu hv hu' hv' in
set_option maxHeartbeats 12500000 in
/-- The physical real coefficient of a tensor in the compressed family
equals the ambient physical coefficient of the same tensor. The equality
holds in every unit separation direction and every pair of rigid frames. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination
    (z : j × l → ℂ) (k : Fin 6) (e : Spatial) (he : ‖e‖ = 1) :
    let ZA := rotateConfiguration (nuclearFragment m ν false) U Z₁
    let ZB := rotateConfiguration (nuclearFragment m ν true) V Z₂
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun p : j × l => rotateClosedForm S.card U (u' p.1))
      (fun p : j × l => rotateClosedForm (n - S.card) V (v' p.2)) z z e k).re =
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun p : a × b => rotateClosedForm S.card U (u p.1))
      (fun p : a × b => rotateClosedForm (n - S.card) V (v p.2)) (T *ᵥ z) (T *ᵥ z) e k).re := by
  apply bodyFrameMultipoleMatrixCoefficient_real_eq_of_nullCone_diagonal_eq m ν Z₁ Z₂ S U V
    (fun p : j × l => u' p.1) (fun p : j × l => v' p.2)
    (fun p : a × b => u p.1) (fun p : a × b => v p.2) z (T *ᵥ z) k h₁ h₂ hNe₁ hNe₂
    (fun p => hu' p.1) (fun p => hv' p.2) (fun p => hu p.1) (fun p => hv p.2) ?_ e he
  intro x hx
  rw [← bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V
    (fun p : j × l => u' p.1) (fun p : j × l => v' p.2) h₁ h₂ hNe₁ hNe₂
    (fun p => hu' p.1) (fun p => hv' p.2),
    ← bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V
    (fun p : a × b => u p.1) (fun p : a × b => v p.2) h₁ h₂ hNe₁ hNe₂
    (fun p => hu p.1) (fun p => hv p.2),
    eval_bodyFrameGroundComplexCoulombMatrix_bilateral_basisCombination m ν Z₁ Z₂ S U V
      u v u' v' W X hW hX h₁ h₂ hNe₁ hNe₂ hu hv hu' hv' k x hx,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end

/-- Independent isometric coefficient embeddings preserve the norm of
the joint coefficient vector under their Kronecker product. -/
theorem norm_toLp_kronecker_mulVec_of_isometric
    {a b j l : Type*} [Fintype a] [Fintype b] [Fintype j] [Fintype l]
    [DecidableEq j] [DecidableEq l]
    (W : Matrix a j ℂ) (X : Matrix b l ℂ) (hW : Wᴴ * W = 1) (hX : Xᴴ * X = 1)
    (z : j × l → ℂ) :
    ‖WithLp.toLp 2 ((W ⊗ₖ X) *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  let T := W ⊗ₖ X
  have hT : Tᴴ * T = 1 := by
    simp only [T, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hW, hX, Matrix.one_kronecker_one]
  change ‖(WithLp.toLp 2 (T *ᵥ z) : EuclideanSpace ℂ (a × b))‖ = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (j × l))‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
  have hInner : star (T *ᵥ z) ⬝ᵥ T *ᵥ z = star z ⬝ᵥ z := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  rw [dotProduct_comm (T *ᵥ z), dotProduct_comm z, hInner]

end Isomerization
