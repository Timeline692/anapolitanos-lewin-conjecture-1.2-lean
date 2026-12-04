import Isomerization.AssignmentReferenceBasis
import Isomerization.RigidAssignmentNeutralGroundEnergyTransfer
import Isomerization.RigidNeutralExpansion

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 10000000 in
/-- A selected neutral assignment has a uniform sixth-order expansion for
the unrestricted molecular ground energy in its transported complete bases. -/
theorem exists_neutralMolecular_sixthOrder_expansion_rigid_uniform_for_assignment (m : Molecule)
    (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (σ : Fin m.electrons → Bool)
    (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (h₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      let Z₁ := rotateConfiguration m₁ A (Q false)
      let Z₂ := rotateConfiguration m₂ B (Q true)
      let u (ij : I × J) := rotateClosedForm S.card A (coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
      let v (ij : I × J) := rotateClosedForm (m.electrons - S.card) B
        (coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
      ∃ dispersion, AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁.le h₂.le u v dispersion ∧
        AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v dispersion
          (fun Y _ _ => groundEnergy m Y) C r₀ := by
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  have hn₁ : 0 < S.card :=
    h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hZ : 0 < m.electrons := hn₂.trans_le (Nat.sub_le _ _)
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
  obtain ⟨D, rD, hD₀, _, hD⟩ := exists_assignmentNeutral_sixthOrder_expansion_rigid_uniform
    m ν σ (Q false) (Q true) hn₁ hn₂ h₁ h₂ u v
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
    (fun ij => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
    (fun A B c => exists_assignmentRigidGroundBasisCoordinates σ m₁ (Q false) m₂ (Q true) A B c hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le))
  obtain ⟨L, rL, hL₀, hL₁, hL⟩ :=
    exists_assignmentNeutral_groundEnergy_transfer_rigid_uniform m ν Q hZ σ hσ hStrict
  have hC : 0 ≤ L + D := add_nonneg hL₀ hD₀
  have hR : 1 ≤ max rL rD := hL₁.trans (le_max_left _ _)
  refine ⟨L + D, max rL rD, hC, hR, fun A B => ?_⟩
  obtain ⟨dispersion, hDispersion, _, _, hBound⟩ := hD A B
  refine ⟨dispersion, hDispersion, hC, hR, ?_⟩
  intro Y c e r hr hSep hY₁ hY₂
  have hSector := hBound Y c e r ((le_max_right _ _).trans hr) hSep hY₁ hY₂
  have hFull := hL A B Y c e.val r ((le_max_left _ _).trans hr) e.property hSep hY₁ hY₂
  have hE : fullProductGroundEnergy m₁ (rotateConfiguration m₁ A (Q false))
      m₂ (rotateConfiguration m₂ B (Q true)) S = fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S := by
    simp only [fullProductGroundEnergy, fragmentGroundEnergy_rotate]
  rw [hE] at hSector ⊢
  exact hFull.2 D _ hSector

end Isomerization
