import Isomerization.AssignmentNeutralExpansion
import Isomerization.AssignmentNeutralGroundEnergyTransfer
import Isomerization.AssignmentReferenceBasis

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 10000000 in
/-- For two fixed oriented shapes with a strictly preferred neutral
allocation, the sixth-order matrix on the complete reference product basis
approximates the unrestricted ground energy. The constants work for all
translations and separation directions. -/
theorem exists_neutralMolecular_sixthOrder_expansion (m : Molecule)
    (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ σ : Fin m.electrons → Bool,
      clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
         let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
         ∃ dispersion, AssignmentNeutralDispersionModel m ν σ (Q false) (Q true) h₁.le h₂.le u v dispersion ∧
           ∃ C r₀ : ℝ, AssignmentNeutralExpansionBound m ν σ (Q false) (Q true) u v dispersion
             (fun Y _ _ => groundEnergy m Y) C r₀) := by
  classical
  obtain ⟨σ, hσ, hZ, hn₁, hn₂, h₁, h₂⟩ := exists_neutralClusterAssignment m ν hNuc₁ hNuc₂
  refine ⟨σ, hσ, h₁, h₂, ?_⟩
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
  obtain ⟨D, hD, B, rB, hB⟩ := exists_assignmentNeutral_sixthOrder_expansion m ν σ (Q false) (Q true)
    hn₁ hn₂ h₁ h₂ u v
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
    (fun c => exists_assignmentGroundBasisCoordinates σ m₁ (Q false) m₂ (Q true) c hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le))
  obtain ⟨A, rA, hA₀, hA₁, hA⟩ := exists_assignmentNeutral_groundEnergy_transfer m ν Q hZ σ hσ hStrict
  rcases hB with ⟨hB₀, hB₁, hBound⟩
  refine ⟨D, hD, A + B, max rA rB, add_nonneg hA₀ hB₀, hA₁.trans (le_max_left _ _), ?_⟩
  intro Y c e r hr hsep hY₁ hY₂
  have hSector := hBound Y c e r ((le_max_right _ _).trans hr) hsep hY₁ hY₂
  have hFull := hA Y c e.val r ((le_max_left _ _).trans hr) e.property hsep hY₁ hY₂
  exact hFull.2 B _ hSector

end Isomerization
