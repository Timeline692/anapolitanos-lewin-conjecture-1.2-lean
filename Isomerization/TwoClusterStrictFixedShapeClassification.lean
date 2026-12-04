import Isomerization.TwoClusterNeutralMomentClassification
import Isomerization.TwoClusterNeutralOctupoleDipoleConnection
import Isomerization.TwoClusterNeutralDoubleQuadrupoleConnection
import Isomerization.NeutralFragmentRelabelSymmetry
import Isomerization.TwoClusterStrictAllocationExterior
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Metric
open scoped BigOperators Matrix ComplexOrder

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem nuclearFragment_nuclei_pos_of_surjective
    {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (a : ι) :
    0 < (nuclearFragment m ν a).nuclei := by
  obtain ⟨j, hj⟩ := hν a
  exact Finset.card_pos.mpr ⟨j, (mem_nuclearFragmentIndices m ν a j).mpr hj⟩

open private nuclearFragmentConfiguration_relabel relabelFragmentShape_translate
  from Isomerization.TwoClusterNeutralBoundary in
/-- Swapping the Boolean labels preserves the strict fixed-shape
connection, with the original nuclei and endpoints unchanged. -/
theorem twoClusterStrictFixedShapeConnection_of_swap
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a)) (E : ℝ) :
    let e := Equiv.swap false true
    TwoClusterStrictFixedShapeConnection m (e.symm ∘ ν) (relabelFragmentShape m ν e Q) E →
    TwoClusterStrictFixedShapeConnection m ν Q E := by
  intro e h
  obtain ⟨R, hR⟩ := h
  have hLayout (Y : Configuration m) (c : Bool → Spatial)
      (hY : ∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a))
      (a : Bool) :
      nuclearFragmentConfiguration m Y (e.symm ∘ ν) a =
        translate (nuclearFragment m (e.symm ∘ ν) a) (c (e a)) (relabelFragmentShape m ν e Q a) := by
    rw [nuclearFragmentConfiguration_relabel, funext hY, relabelFragmentShape_translate]
  have hDist (c : Bool → Spatial) : dist (c (e true)) (c (e false)) = dist (c true) (c false) := by
    change dist (c (Equiv.swap false true true)) (c (Equiv.swap false true false)) = _
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left, dist_comm]
  refine ⟨R, fun Y W cY cW hDY hDW hY hW hEY hEW => ?_⟩
  exact hR Y W (cY ∘ e) (cW ∘ e) ((hDist cY).symm ▸ hDY) ((hDist cW).symm ▸ hDW)
    (hLayout Y cY hY) (hLayout W cW hW) hEY hEW

local instance strictTwoClusterSO3Topology : IsTopologicalGroup SpatialSO3 where
  continuous_mul := SpatialSO3.continuous_multiplication
  continuous_inv := SpatialSO3.continuous_inverse

local instance strictTwoClusterSO3Measurable : MeasurableSpace SpatialSO3 := borel SpatialSO3
local instance strictTwoClusterSO3Borel : BorelSpace SpatialSO3 := ⟨rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
private theorem exists_strict_twoCluster_higherMomentDipole_connection
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hStrict : ∀ q : ElectronAllocation Bool m.electrons, q ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a))
    {p : ℕ} (hp : p = 2 ∨ p = 3)
    (hLeft : HasMaximalNeutralGroundAxialOrder m ν false (Q false) p)
    (hRight : HasMaximalNeutralGroundAxialOrder m ν true (Q true) 1) :
    TwoClusterStrictFixedShapeConnection m ν Q (fragmentThreshold (nuclearFragment m ν) Q m.electrons) := by
  have hN₁ := nuclearFragment_nuclei_pos_of_surjective m ν hν false
  have hN₂ := nuclearFragment_nuclei_pos_of_surjective m ν hν true
  let μ : Measure SpatialSO3 := Measure.haar
  obtain ⟨σ, hσ, _, _, _, h₁, h₂⟩ := exists_neutralClusterAssignment m ν hN₁ hN₂
  obtain ⟨⟨ρ, hρ⟩, hMax⟩ := hasMaximalNeutralGroundAxialOrder_on_electron_count m ν false (Q false) p h₁ hLeft
  have hMax₁ := (hasMaximalNeutralGroundAxialOrder_on_electron_count m ν true (Q true) 1 h₂ hRight).2
  rcases hp with rfl | rfl
  · exact exists_twoCluster_strict_neutralQuadrupoleDipole_fixedShape_connection_of_maximal_orders μ
      m ν hν Q base hN₁ hN₂ hStrict σ hσ h₁ h₂ ρ hρ hMax hMax₁
  · exact exists_twoCluster_strict_neutralOctupoleDipole_fixedShape_connection_of_maximal_orders μ
      m ν hν Q base hN₁ hN₂ hStrict σ hσ h₁ h₂ ρ hρ hMax hMax₁

set_option maxRecDepth 12000 in
set_option maxHeartbeats 13000000 in
/-- Every pair of nonempty labelled fragments at fixed shapes admits
actual strict paths between sufficiently distant strict entrances at
its own dissociation threshold. The result is unanchored so that a
compact path can carry an additional spectator with a strict margin. -/
theorem exists_twoCluster_strict_fixedShape_connection_at_threshold
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m) :
    TwoClusterStrictFixedShapeConnection m ν Q (fragmentThreshold (nuclearFragment m ν) Q m.electrons) := by
  have hN₁ := nuclearFragment_nuclei_pos_of_surjective m ν hν false
  have hN₂ := nuclearFragment_nuclei_pos_of_surjective m ν hν true
  rcases strictNeutral_or_exists_optimalAllocation_oppositeCharges m ν Q with hStrict | ⟨s, hOpt, hOpp⟩
  · obtain ⟨p, hp, _, hLeft, hMaxLeft⟩ := exists_canonical_neutralGroundAxialOrder_through_five m ν false (Q false)
    obtain ⟨q, hq, _, hRight, hMaxRight⟩ := exists_canonical_neutralGroundAxialOrder_through_five m ν true (Q true)
    by_cases hLarge : 6 ≤ p + q
    · exact exists_twoCluster_strict_fixedShape_connection_of_dispersion m ν Q base hN₁ hN₂
        hStrict p q hLarge hLeft hRight
    have hMax₁ := hMaxLeft (show p < 5 by omega)
    have hMax₂ := hMaxRight (show q < 5 by omega)
    let μ : Measure SpatialSO3 := Measure.haar
    have hCases : (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 2) ∨ p + q = 5 ∨
        ((p = 2 ∨ p = 3) ∧ q = 1) ∨ (p = 1 ∧ (q = 2 ∨ q = 3)) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hFive | ⟨hHigher, rfl⟩ | ⟨rfl, hHigher⟩
    · obtain ⟨σ, hσ, _, _, _, h₁, h₂⟩ := exists_neutralClusterAssignment m ν hN₁ hN₂
      obtain ⟨d₁, hD₁⟩ := exists_unit_posDef_dipole_pencil_of_unavoidable_neutral_groundDipole
        m ν false (Q false) hN₁ h₁ hMax₁.hasUnavoidableDipole
      obtain ⟨d₂, hD₂⟩ := exists_unit_posDef_dipole_pencil_of_unavoidable_neutral_groundDipole
        m ν true (Q true) hN₂ h₂ hMax₂.hasUnavoidableDipole
      exact exists_twoCluster_strict_neutralDipole_fixedShape_connection_of_pencils_posDef μ
        m ν hν Q base hN₁ hN₂ hStrict σ hσ h₁ h₂ d₁ d₂ hD₁ hD₂
    · obtain ⟨σ, hσ, _, _, _, h₁, h₂⟩ := exists_neutralClusterAssignment m ν hN₁ hN₂
      obtain ⟨⟨ρ, hρ⟩, hA⟩ := hasMaximalNeutralGroundAxialOrder_on_electron_count m ν false (Q false) 2 h₁ hMax₁
      obtain ⟨⟨τ, hτ⟩, hB⟩ := hasMaximalNeutralGroundAxialOrder_on_electron_count m ν true (Q true) 2 h₂ hMax₂
      exact exists_twoCluster_strict_neutralDoubleQuadrupole_fixedShape_connection_of_maximal_orders μ
        m ν hν Q base hN₁ hN₂ hStrict σ hσ h₁ h₂ ρ τ hρ hτ hA hB
    · have hn : 0 < m.electrons := (exists_neutralClusterAssignment m ν hN₁ hN₂).choose_spec.2.1
      exact exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_product μ
        m ν hν hn Q base hN₁ hN₂ hStrict hp hq hFive hMax₁.hasMixtureAxialOrder hMax₂.hasMixtureAxialOrder
    · exact exists_strict_twoCluster_higherMomentDipole_connection m ν hν Q base hStrict hHigher hMax₁ hMax₂
    · let e : Bool ≃ Bool := Equiv.swap false true
      let ν' := e.symm ∘ ν
      let Q' := relabelFragmentShape m ν e Q
      have hν' : Function.Surjective ν' := e.symm.surjective.comp hν
      have hStrict' := (strictNeutralFragmentAllocation_relabel_iff m ν e Q).mpr hStrict
      have hMax'₁ : HasMaximalNeutralGroundAxialOrder m ν' false (Q' false) q := by
        change HasMaximalNeutralGroundAxialOrder m (e.symm ∘ ν) false (relabelFragmentShape m ν e Q false) q
        rw [hasMaximalNeutralGroundAxialOrder_relabel, show e false = true from Equiv.swap_apply_left false true]
        exact hMax₂
      have hMax'₂ : HasMaximalNeutralGroundAxialOrder m ν' true (Q' true) 1 := by
        change HasMaximalNeutralGroundAxialOrder m (e.symm ∘ ν) true (relabelFragmentShape m ν e Q true) 1
        rw [hasMaximalNeutralGroundAxialOrder_relabel, show e true = false from Equiv.swap_apply_right false true]
        exact hMax₁
      have hThreshold : fragmentThreshold (nuclearFragment m ν') Q' m.electrons =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons := fragmentThreshold_relabel m ν e Q _
      have h := exists_strict_twoCluster_higherMomentDipole_connection m ν' hν' Q' base hStrict' hHigher hMax'₁ hMax'₂
      exact twoClusterStrictFixedShapeConnection_of_swap m ν Q _ (hThreshold ▸ h)
  · exact exists_twoCluster_strict_fixedShape_connection_of_ionic m ν Q base s hOpt hOpp

end Isomerization
