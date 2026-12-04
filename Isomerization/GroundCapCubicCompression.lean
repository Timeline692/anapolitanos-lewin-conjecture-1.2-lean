import Isomerization.CapCubicCompressionStep
import Isomerization.GroundQuarticDirectionPolynomial

open Set MvPolynomial
open scoped BigOperators Matrix Kronecker ComplexOrder

noncomputable section
namespace Isomerization

/-- The physical product-basis matrix of the quartic coefficient in a real direction. -/
def bodyFramePhysicalQuarticGroundMatrix {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card)) (e : Spatial) :
    Matrix (a × b) (a × b) ℂ :=
  fun i j => bodyFrameMultipoleMatrixCoefficient m ν
    (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
    (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
    (fun k : a × b => rotateClosedForm S.card U₁ (u k.1))
    (fun k : a × b => rotateClosedForm (n - S.card) U₂ (v k.2)) (Pi.single i 1) (Pi.single j 1) e 4

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
/-- The cap cubic filtration step for the actual quartic ground coefficient.
The two surviving axial moments are identified with the compressed operators in the chosen basis. -/
theorem bodyFrameCapCubicMoment_slices_mem_compressionNext
    {n : ℕ} {E a b : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W)
    (M : Fin 3 → Fin 3 → Fin 3 → E →ₗ[ℂ] E) (slice : b → W)
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty) :
    let ξ (p : a × b) := basis.repr (slice p.2) p.1
    let A (i j k : Fin 3) := (capCompressedLinearMap W (M i j k)).toMatrix basis basis
    let L (z : Fin 3 → ℂ) (k : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ z k u
    let R (z : Fin 3 → ℂ) (k : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ z k v
    let P (e : UnitSpatialSphere) := bodyFramePhysicalQuarticGroundMatrix m ν Z₁ Z₂ S U₁ U₂ u v e.val
    (∀ i j k, A i j k = A j i k) →
    (∀ i j k, A i j k = A i k j) →
    (∀ i, ∑ j, A i j j = 0) →
    (∀ z ∈ complexNullCone, L z 1 = 0 ∧ L z 2 = 0) →
    (∀ z ∈ complexNullCone, L z 3 = ∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k) →
    (∀ z ∈ complexNullCone, R z 1 = B z) →
    (∀ e ∈ C, (P e).PosSemidef) → (∀ e ∈ C, (star ξ ⬝ᵥ (P e) *ᵥ ξ).re ≤ 0) →
    ∀ l, (slice l : E) ∈ capCompressionNext W (fun ijk : Fin 3 × Fin 3 × Fin 3 => M ijk.1 ijk.2.1 ijk.2.2) := by
  intro ξ A L R P hSwap₁ hSwap₂ hTrace hLower hCubic hDipole hPos hExp
  let K := bodyFrameGroundQuarticDirectionMatrix m ν Z₁ Z₂ S U₁ U₂ u v
  have hK (i j : a × b) : (K i j).IsHomogeneous 4 :=
    bodyFrameGroundQuarticDirectionMatrix_isHomogeneous m ν Z₁ Z₂ S U₁ U₂ u v i j
  have hReal (e : UnitSpatialSphere) : K.map (eval (fun i => (e.val i : ℂ))) = P e := by
    have he : ‖e.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using e.property
    refine Matrix.ext fun i j => ?_
    exact eval_bodyFrameGroundQuarticDirectionMatrix_of_unit
      m ν Z₁ Z₂ S U₁ U₂ u v e.val he h₁ h₂ hNeutral₁.le hNeutral₂.le hu hv i j
  have hCone (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      K.map (eval z) = (-35 / 2 : ℂ) • ((∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k) ⊗ₖ B z) := by
    have hExact := eval_bodyFrameGroundQuarticDirectionMatrix_of_complexNullCone
      m ν Z₁ Z₂ S U₁ U₂ u v z hz h₁ h₂ hNeutral₁ hNeutral₂ hu hv
    change K.map (eval z) = (105 / 4 : ℂ) • (L z 2 ⊗ₖ R z 2) -
      (35 / 2 : ℂ) • (L z 1 ⊗ₖ R z 3 + L z 3 ⊗ₖ R z 1) at hExact
    rw [hExact, (hLower z hz).1, (hLower z hz).2, hCubic z hz, hDipole z hz]
    simp only [Matrix.zero_kronecker, smul_zero, zero_add, zero_sub, neg_div, neg_smul]
  exact capCubicMoment_slices_mem_compressionNext W basis M slice B hB d hd K hK
    (-35 / 2) (by norm_num) hC hNonempty hSwap₁ hSwap₂ hTrace hCone
    (fun e he => by rw [hReal e]; exact hPos e he)
    (fun e he => by rw [hReal e]; exact hExp e he)

end Isomerization
