import Isomerization.ClosePairNormalizedGroundProjection
import Isomerization.CoulombGroundSpanNuclearReindex
import Isomerization.AmbientTensorSpanTransport

open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
/-- Ground projection of an old pair supplies an ensemble indexed by a
fixed reference-fragment basis. Its original physical normalization,
including the known labelled-cell count, fixes the L² error. -/
theorem exists_closePair_normalized_ambientGroundEnsemble_near {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (σ : Fin n → Bool)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let q := clusterAssignmentAllocation σ
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂
    let E₀ := fragmentGroundEnergy m₁ (Q false) S.card + fragmentGroundEnergy m₂ (Q true) (n - S.card)
    ∃ g > 0, ∀ (Y : Configuration m) (c : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      ∀ (R d : ℝ), 0 < R → 0 < d →
      (Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) →
      (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ R) →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
        closedMass u = 1 → closedFragmentEnergyForm m Y n u ≤ E₀ →
        clusterCrossNormBound m n d / g < 1 →
        let a := fun i => (translateFermionL2 S.card (c false) (formEmbedding S.card
          (coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i))).val
        let b := fun j => (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card)
          (coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j))).val
        let w := (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
          occupationAssignmentPhysicalComponent R c σ (formEmbedding n u)
        Orthonormal ℂ b ∧ ∃ U : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (n - S.card))) →
          FermionAmbientL2 S.card,
          (∀ j, U j ∈ Submodule.span ℂ (Set.range a)) ∧ (∑ j, ‖U j‖ ^ 2) = 1 ∧
          ‖∑ j, spinorAmbientProduct S (U j) (b j)‖ = 1 ∧
          ‖(∑ j, spinorAmbientProduct S (U j) (b j)) - w‖ ≤ 2 * Real.sqrt (clusterCrossNormBound m n d / g) := by
  intro S q m₁ m₂ hb₁ hb₂ E₀
  obtain ⟨g, hg, hProjection⟩ := exists_closePair_normalized_ambientGroundTensor_near m ν Q σ h₁ h₂
  refine ⟨g, hg, ?_⟩
  intro Y c hLayout R d hR hd hSep hFour hNuc u hu huMass hE hSmall a b w
  let Ya := nuclearFragmentConfiguration m Y ν false
  let Yb := nuclearFragmentConfiguration m Y ν true
  let hba := fragmentBindingCondition_of_le_charge m₁ Ya h₁
  let hbb := fragmentBindingCondition_of_le_charge m₂ Yb h₂
  let a₀ := fun i => (coulombGroundBasisVectorOfBinding m₁ Ya hba i).val
  let b₀ := fun j => (coulombGroundBasisVectorOfBinding m₂ Yb hbb j).val
  have ha : Submodule.span ℂ (Set.range a₀) = Submodule.span ℂ (Set.range a) :=
    span_ambientCoulombGroundBasis_eq_translated_reindex m₁ m₁ (Q false) Ya (c false) (Equiv.refl _)
      (fun _ => rfl) (fun i => congrArg (fun X : Configuration m₁ => X.val i) (hLayout false)) hb₁ hba
  have hb : Submodule.span ℂ (Set.range b₀) = Submodule.span ℂ (Set.range b) :=
    span_ambientCoulombGroundBasis_eq_translated_reindex m₂ m₂ (Q true) Yb (c true) (Equiv.refl _)
      (fun _ => rfl) (fun j => congrArg (fun X : Configuration m₂ => X.val j) (hLayout true)) hb₂ hbb
  have hOrtho : Orthonormal ℂ b := orthonormal_translated_ambientCoulombGroundBasisFormOfBinding _ _ hb₂ (c true)
  obtain ⟨p, hp, hpMass, hpNear⟩ := hProjection Y c hLayout R d hR hd hSep hFour hNuc u hu huMass hE hSmall
  have hp' : p ∈ ambientTensorSpan S a b := ambientTensorSpan_le_of_factorSpans S a₀ b₀ a b ha.le hb.le hp
  obtain ⟨U, hU, hEq, hMass⟩ := exists_ambientTensorSpan_spectator_decomposition S a b hOrtho p hp'
  refine ⟨hOrtho, U, hU, ?_, hEq ▸ hpMass, ?_⟩
  · rwa [hpMass, one_pow] at hMass
  · exact hEq ▸ hpNear

end Isomerization
