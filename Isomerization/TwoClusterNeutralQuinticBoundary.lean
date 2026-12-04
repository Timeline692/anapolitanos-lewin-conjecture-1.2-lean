import Isomerization.TwoClusterNeutralQuinticProductConnection
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := SpatialSO3.continuous_multiplication
  continuous_inv := SpatialSO3.continuous_inverse

local instance : MeasurableSpace SpatialSO3 := borel SpatialSO3
local instance : BorelSpace SpatialSO3 := ⟨rfl⟩

set_option maxHeartbeats 5000000 in
/-- The leading quintic neutral branch satisfies the actual local boundary
splice at equality with the dissociation threshold. -/
theorem exists_twoClusterBoundaryPatch_of_neutral_quintic
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 5)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
    HasNeutralGroundMixtureAxialOrder m ν false (Z false) p →
    HasNeutralGroundMixtureAxialOrder m ν true (Z true) q →
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro ν Z hStrict hLeft hRight
  have hν : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  have hn : 0 < m.electrons := by
    obtain ⟨j, _⟩ := hν false
    exact Finset.sum_pos' (fun k _ => Nat.zero_le (m.charge k))
      ⟨j, Finset.mem_univ _, m.positive j⟩
  have hThreshold : fragmentThreshold (nuclearFragment m ν) Z m.electrons = c :=
    (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).trans hLevel
  obtain ⟨Y₀, _, _, _, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  let μ : Measure SpatialSO3 := Measure.haar
  have hTarget := exists_twoCluster_neutralQuintic_fixedShape_connection_of_product μ m i ν hν hn Z
    (Y₀ 0) (relabelNuclearCluster_nuclei_pos x ξ false) (relabelNuclearCluster_nuclei_pos x ξ true)
    hStrict hp hq hpq hLeft hRight
  apply exists_twoClusterBoundaryShellPatch_of_targetConnection x Q hQ ξ
  simpa only [hThreshold] using hTarget

end Isomerization
