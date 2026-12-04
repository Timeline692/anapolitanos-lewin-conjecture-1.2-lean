import Isomerization.ClusterOccupationLower
import Isomerization.FragmentGroundBasis
import Isomerization.OptimalAllocationBinding

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem twoFragment_assignment_cards (σ : Fin n → Bool) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false) :
    S.card = q.val false ∧ n - S.card = q.val true := by
  have hleft : S.card = q.val false := by
    rw [hS, electronicRegionIndices_some_comp_card, hσ]
  have hsum := q.property
  rw [Fintype.sum_bool] at hsum
  exact ⟨hleft, by omega⟩

/-- A minimizing allocation through total neutrality gives the strict binding
conditions at both representative electronic occupations. -/
theorem fragmentBindingCondition_twoFragment_optimalAllocation (m : Molecule)
    (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hnZ : n ≤ m.electrons) (q : ElectronAllocation Bool n)
    (hmin : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Q n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false) :
    FragmentBindingCondition (nuclearFragment m ν false) (Q false) S.card ∧
      FragmentBindingCondition (nuclearFragment m ν true) (Q true) (n - S.card) := by
  have hcharge : n ≤ ∑ a, (nuclearFragment m ν a).electrons := by
    rwa [sum_nuclearFragment_electrons]
  have hbinding (a : Bool) : FragmentBindingCondition (nuclearFragment m ν a) (Q a) (q.val a) :=
    fragmentGroundEnergy_occupied_binding_of_optimalAllocation (nuclearFragment m ν) Q hcharge q hmin a
  obtain ⟨hleft, hright⟩ := twoFragment_assignment_cards σ q hσ S hS
  constructor
  · rw [hleft]
    exact hbinding false
  · rw [hright]
    exact hbinding true

end Isomerization
