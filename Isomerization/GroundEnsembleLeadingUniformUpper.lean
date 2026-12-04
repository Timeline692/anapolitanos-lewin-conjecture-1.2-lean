import Isomerization.GroundMixedLeadingUniformUpper

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11500000 in
/-- A rigid expansion for a selected neutral assignment gives one uniform
leading-order bound for all normalized finite ensembles in the same
basis. The cancellations need only hold for the ensemble expectation. -/
theorem exists_ensemble_groundProduct_leading_upper_rigid_uniform
    {n : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (C r₀ : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (h₁ : S.card = m₁.electrons) (h₂ : n - S.card = m₂.electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card) (_ : 0 ≤ C)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u i))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer m₂ (Q true) (n - S.card) (v i)),
    let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
    let shape₁ (A : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₁ A (Q false)
    let shape₂ (B : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₂ B (Q true)
    let uA (A : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm S.card A (u i)
    let vB (B : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm (n - S.card) B (v i)
    let P (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (z : EuclideanSpace ℂ ι) (k : Fin 4) :=
      (bodyFrameMultipoleMatrixCoefficient m ν (shape₁ A) (shape₂ B) S (uA A) (vB B)
        (fun i => z i) (fun i => z i) e k.succ.succ).re
    (∀ A B, ∃ (D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ ι → ℂ),
        AssignmentNeutralDispersionModel m ν σ (shape₁ A) (shape₂ B) h₁.le h₂.le (uA A) (vB B) D ∧
        AssignmentNeutralExpansionBound m ν σ (shape₁ A) (shape₂ B) (uA A) (vB B) D
          (fun Y _ _ => groundEnergy m Y) C r₀) →
    ∃ C₁ ≥ 0, ∀ (z : β → EuclideanSpace ℂ ι) (w : β → ℝ),
      (∀ i, ‖z i‖ = 1) → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → ∀ k : Fin 4,
      (∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1}) (j : Fin 4),
        j < k → (∑ i, w i * P A B e.val (z i) j) = 0) →
      ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1})
        (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
        r₀ ≤ r → c true - c false = r • e.val →
        nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) (shape₁ A) →
        nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) (shape₂ B) →
        r ^ (k.val + 3) * (groundEnergy m Y - E₀) ≤ (∑ i, w i * P A B e.val (z i) k) + C₁ / r := by
  intro S m₁ m₂ h₁ h₂ hn₁ hn₂ hC u v hu hv E₀ shape₁ shape₂ uA vB P hExpansion
  obtain ⟨M, hM, hPermanent⟩ := exists_neutral_permanent_coefficients_abs_le_rigid_uniform
    m ν σ (Q false) (Q true) u v hn₁ hn₂ h₁ h₂ hu hv
  refine ⟨4 * M + C, by positivity, ?_⟩
  intro z w hz hw hSum k hLower A B e Y c r hr hSep hY₁ hY₂
  obtain ⟨D, hD, hBound⟩ := hExpansion A B
  have hU (i : ι) : IsClosedFragmentGroundMinimizer m₁ (shape₁ A) S.card (uA A i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A _ (hu i)
  have hV (i : ι) : IsClosedFragmentGroundMinimizer m₂ (shape₂ B) (n - S.card) (vB B i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B _ (hv i)
  let q (i : β) (j : Fin 4) := neutralRayleighCoefficient m ν (shape₁ A) (shape₂ B) S (uA A) (vB B)
    e.val (z i) 0 j
  have hCoef (i : β) (j : Fin 4) : q i j = P A B e.val (z i) j := by
    simp only [q, neutralRayleighCoefficient, P, Complex.zero_re, ite_self, sub_zero]
  have hMean (j : Fin 4) : (∑ i, w i * q i j) = ∑ i, w i * P A B e.val (z i) j :=
    Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (hCoef i j)
  have hRaw : r ^ (k.val + 3) * (groundEnergy m Y -
      fullProductGroundEnergy m₁ (shape₁ A) m₂ (shape₂ B) S) ≤
      (∑ i, w i * q i k) + (4 * M + C) / r :=
    hBound.fixed_ensemble_upper_scaled_leading_order hD hn₁ hn₂ hU hV e z hz w hw hSum hM k
      (fun i j => (hCoef i j).trans_le ((le_abs_self _).trans (hPermanent A B Y c e.val e.property.le
        hY₁ hY₂ (z i) (hz i).le j)))
      (fun j hj => (hMean j).trans (hLower A B e j hj)) Y c r hr hSep hY₁ hY₂
  have hEnergy : fullProductGroundEnergy m₁ (shape₁ A) m₂ (shape₂ B) S = E₀ := by
    change fragmentGroundEnergy m₁ (rotateConfiguration m₁ A (Q false)) S.card +
      fragmentGroundEnergy m₂ (rotateConfiguration m₂ B (Q true)) (n - S.card) = _
    rw [fragmentGroundEnergy_rotate, fragmentGroundEnergy_rotate]
    rfl
  rwa [hEnergy, hMean k] at hRaw

end Isomerization
