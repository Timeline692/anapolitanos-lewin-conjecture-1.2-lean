import Isomerization.AssignmentNeutralUniformSixth
import Isomerization.RigidNeutralMolecularExpansion

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 7000000 in
/-- With strictly preferred neutral allocation, a fixed finite ground
ensemble with cancelling lower permanent expectations gives an actual
inverse-sixth energy bound with one remainder for every rigid frame. -/
theorem exists_neutralMolecular_ensemble_sixth_upper_rigid_uniform
    {β : Type*} [Fintype β]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ d, Configuration (nuclearFragment m ν d))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) :
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
           ∀ (z : β → EuclideanSpace ℂ (I × J)) (w : β → ℝ),
           (∀ b, ‖z b‖ = 1) → (∀ b, 0 ≤ w b) → (∑ b, w b) = 1 →
           ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1}),
             let ZA := rotateConfiguration m₁ A (Q false)
             let ZB := rotateConfiguration m₂ B (Q true)
             let u (ij : I × J) := rotateClosedForm S.card A (coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
             let v (ij : I × J) := rotateClosedForm (m.electrons - S.card) B
               (coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
             let p (k : Fin 4) := ∑ b, w b * neutralRayleighCoefficient m ν ZA ZB S u v e.val (z b) 0 k
             (∀ k : Fin 4, k < 3 → p k = 0) →
             ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
               r₀ ≤ r → c true - c false = r • e.val →
               nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) ZA →
               nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) ZB →
               r ^ (6 : ℕ) * (groundEnergy m Y - E₀) ≤ p 3 + C / r) := by
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  refine ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, ?_⟩
  intro z w hz hw hSum A B e ZA ZB u v p hZero Y c r hr hSep hY₁ hY₂
  obtain ⟨dispersion, hD, hBound⟩ := hExpansion A B
  have hu (ij) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (u ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A _
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
  have hv (ij) : IsClosedFragmentGroundMinimizer m₂ ZB (m.electrons - S.card) (v ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B _
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
  have hUpper := hBound.fixed_ensemble_upper_scaled_sixth hD hn₁ hn₂ hu hv e z hz w hw hSum
    hZero Y c r hr hSep hY₁ hY₂
  simpa only [ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_rotate] using hUpper

end Isomerization
