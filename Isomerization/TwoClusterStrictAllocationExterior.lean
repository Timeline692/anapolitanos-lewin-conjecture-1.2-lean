import Isomerization.TwoClusterStrictReferenceConnection
import Isomerization.TwoClusterDispersionLayouts
import Isomerization.TwoClusterRayBinding

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- When an optimal ionic occupation is available, including a tie
with neutrality, the unanchored two-fragment path is strict. -/
theorem exists_twoCluster_strict_fixedShape_connection_of_ionic
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (q : ElectronAllocation Bool m.electrons)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hOpp : ∃ a b : Bool, q.val a < (nuclearFragment m ν a).electrons ∧
      (nuclearFragment m ν b).electrons < q.val b) :
    TwoClusterStrictFixedShapeConnection m ν Q (fragmentThreshold (nuclearFragment m ν) Q m.electrons) := by
  obtain ⟨R, _, hR⟩ := exists_groundEnergy_lt_fragmentThreshold_on_separated_ionic_layouts m ν Q q hOpt hOpp
  exact exists_twoCluster_strict_fixedShape_connection_of_uniform_exterior m ν Q base _ R hR

/-- A uniform dispersion margin in all directions gives the strict
two-fragment connection in the high-cancellation neutral case. -/
theorem exists_twoCluster_strict_fixedShape_connection_of_dispersion
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ q : ElectronAllocation Bool m.electrons, q ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a))
    (p q : ℕ) (hOrder : 6 ≤ p + q) :
    (let f := nuclearFragment m ν false
     let b : FragmentBindingCondition f (Q false) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Q false) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Q false) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < p,
       ρ.axialMoment m ν false (Q false) (coulombGroundBasisFormOfBinding f (Q false) b) e j = 0) →
    (let f := nuclearFragment m ν true
     let b : FragmentBindingCondition f (Q true) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Q true) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Q true) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < q,
       ρ.axialMoment m ν true (Q true) (coulombGroundBasisFormOfBinding f (Q true) b) e j = 0) →
    TwoClusterStrictFixedShapeConnection m ν Q (fragmentThreshold (nuclearFragment m ν) Q m.electrons) := by
  intro hLeft hRight
  obtain ⟨R, _, hR⟩ := exists_groundEnergy_lt_fragmentThreshold_on_dispersion_layouts m ν Q hNuc₁ hNuc₂
    hStrict p q hOrder hLeft hRight
  exact exists_twoCluster_strict_fixedShape_connection_of_uniform_exterior m ν Q base _ R hR

end Isomerization
