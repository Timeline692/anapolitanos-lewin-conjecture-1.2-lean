import Isomerization.TwoClusterNeutralOctupoleDipoleConnection
import Isomerization.TwoClusterNeutralQuadrupoleDipoleBoundary
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

local instance octupoleDipoleSO3Topology : IsTopologicalGroup SpatialSO3 where
  continuous_mul := SpatialSO3.continuous_multiplication
  continuous_inv := SpatialSO3.continuous_inverse

local instance octupoleDipoleSO3Measurable : MeasurableSpace SpatialSO3 := borel SpatialSO3
local instance octupoleDipoleSO3Borel : BorelSpace SpatialSO3 := ⟨rfl⟩

set_option maxHeartbeats 7500000 in
/-- The maximally octupolar and dipolar fragments can be spliced at
their strictly neutral dissociation threshold. The labelling chooses
the octupolar fragment as false. -/
theorem exists_twoClusterBoundaryPatch_of_neutral_octupole_dipole
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
    HasMaximalNeutralGroundAxialOrder m ν false (Z false) 3 →
    HasMaximalNeutralGroundAxialOrder m ν true (Z true) 1 →
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro ν Z hStrict hLeft hRight
  have hν : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  have hNuc₁ := relabelNuclearCluster_nuclei_pos x ξ false
  have hNuc₂ := relabelNuclearCluster_nuclei_pos x ξ true
  obtain ⟨σ, hσ, _, _, _, hN₁, hN₂⟩ := exists_neutralClusterAssignment m ν hNuc₁ hNuc₂
  obtain ⟨⟨ρ, hρ⟩, hMax₃⟩ := hasMaximalNeutralGroundAxialOrder_on_electron_count m ν false (Z false) 3 hN₁ hLeft
  have hMax₁ := (hasMaximalNeutralGroundAxialOrder_on_electron_count m ν true (Z true) 1 hN₂ hRight).2
  have hThreshold : fragmentThreshold (nuclearFragment m ν) Z m.electrons = c :=
    (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).trans hLevel
  obtain ⟨Y₀, _, _, _, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  let μ : Measure SpatialSO3 := Measure.haar
  have hTarget := exists_twoCluster_neutralOctupoleDipole_fixedShape_connection_of_maximal_orders μ
    m i ν hν Z (Y₀ 0) hNuc₁ hNuc₂ hStrict σ hσ hN₁ hN₂ ρ hρ hMax₃ hMax₁
  apply exists_twoClusterBoundaryShellPatch_of_targetConnection x Q hQ ξ
  simpa only [hThreshold] using hTarget

end Isomerization
