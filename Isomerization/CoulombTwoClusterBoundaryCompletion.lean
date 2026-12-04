import Isomerization.CoulombRemainingBoundaryCases
import Isomerization.TwoClusterNeutralDoubleQuadrupoleBoundary

open Set

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- Every two-cluster boundary at equality with its dissociation
threshold has a local connection inside the embedded closed sublevel. -/
theorem exists_twoClusterBoundaryPatch_at_equal_threshold
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hTwo : Fintype.card (NuclearClusterIndex x) = 2)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  let ξ : Bool ≃ NuclearClusterIndex x := Fintype.equivOfCardEq (Fintype.card_bool.trans hTwo.symm)
  exact exists_twoClusterBoundaryPatch_of_doubleQuadrupoleSplice x Q hQ ξ hLevel
    (exists_twoClusterBoundaryPatch_of_neutral_double_quadrupole x Q hQ ξ hLevel)

/-- The remaining hypothesis for Conjecture 1.2 is the strict fixed-shape
connection at equality boundaries with at least three fragments. -/
theorem conjecture12_of_multiCluster_fixedShape
    (hMulti : ∀ {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
      (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a)),
      (∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) →
      3 ≤ Fintype.card (NuclearClusterIndex x) →
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c →
      let ν := nuclearClusterLabel x
      ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : NuclearClusterIndex x → Spatial),
        Pairwise (fun a b => L ≤ dist (cY a) (cY b)) →
        Pairwise (fun a b => L ≤ dist (cW a) (cW b)) →
        (Y, cY) ∈ fixedShapeCentreLayouts m ν Q →
        (W, cW) ∈ fixedShapeCentreLayouts m ν Q →
        groundEnergy m Y < c → groundEnergy m W < c →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
          (anchorConfiguration i Y) (anchorConfiguration i W)) :
    conjecture12 := by
  refine conjecture12_of_doubleQuadrupole_and_multiCluster_fixedShape ?_ hMulti
  intro m i x c Q hQ ξ hLevel
  exact exists_twoClusterBoundaryPatch_of_neutral_double_quadrupole x Q hQ ξ hLevel

end Isomerization
