import Isomerization.CoulombCriticalBoundary
import Isomerization.MultiClusterBoundShapeBoundaryShellPatch
import Isomerization.TwoClusterCriticalClassification

open Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 9500 in
set_option maxHeartbeats 8000000 in
/-- The full conjecture reduces to the double-quadrupole two-fragment
splice and strict fixed-shape connections for three or more fragments.
All other two-fragment allocation and moment orders are discharged. -/
theorem conjecture12_of_doubleQuadrupole_and_multiCluster_fixedShape
    (hDouble : ∀ {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
      (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a)),
      (∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) →
      ∀ (ξ : Bool ≃ NuclearClusterIndex x),
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c →
      let ν := ξ.symm ∘ nuclearClusterLabel x
      let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
      (∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
        (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
          ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
      HasMaximalNeutralGroundAxialOrder m ν false (Z false) 2 →
      HasMaximalNeutralGroundAxialOrder m ν true (Z true) 2 →
      let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
      ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
          JoinedIn (nuclearEmbedding '' S) y z)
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
  apply conjecture12_of_boundary_splices_at_equal_threshold
  intro m i a b _ _ _ energy c x hx hBoundary Q hQ hLevel
  have hNontrivial := compactifiedCoulombSublevel_boundary_nontrivial_clusters hx hBoundary
  have hCard : 1 < Fintype.card (NuclearClusterIndex x) := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivial
  by_cases hTwo : Fintype.card (NuclearClusterIndex x) = 2
  · let ξ : Bool ≃ NuclearClusterIndex x := Fintype.equivOfCardEq (Fintype.card_bool.trans hTwo.symm)
    exact exists_twoClusterBoundaryPatch_of_doubleQuadrupoleSplice x Q hQ ξ hLevel (hDouble x Q hQ ξ hLevel)
  · exact exists_multiClusterBoundaryShellPatch_of_fixedShapeTargetConnection x hx hBoundary Q hQ
      (hMulti x Q hQ (by omega) hLevel)

end Isomerization
