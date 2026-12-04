import Isomerization.CoulombTwoClusterBoundaryCompletion
import Isomerization.MultiClusterChargedFixedShapeConnection

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The strict connection at fixed shapes descends to the original
anchored closed sublevel when the neutral allocation is suboptimal. -/
theorem exists_anchored_multiCluster_fixedShape_connection_of_neutral_nonoptimal
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hClusters : Nontrivial (NuclearClusterIndex x))
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c)
    (hNeutral : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons <
      ∑ a, fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) a) (Q a)
        (nuclearFragment m (nuclearClusterLabel x) a).electrons) :
    let ν := nuclearClusterLabel x
    ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : NuclearClusterIndex x → Spatial),
      Pairwise (fun a b => L ≤ dist (cY a) (cY b)) →
      Pairwise (fun a b => L ≤ dist (cW a) (cW b)) →
      (Y, cY) ∈ fixedShapeCentreLayouts m ν Q →
      (W, cW) ∈ fixedShapeCentreLayouts m ν Q →
      groundEnergy m Y < c → groundEnergy m W < c →
      JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  intro ν
  classical
  let I := NuclearClusterIndex x
  letI : Nontrivial I := hClusters
  letI : LinearOrder I := LinearOrder.lift' (fun a : I => a.out) (by
    intro a b hab
    exact (nuclearClusterLabel_out a).symm.trans ((congrArg ν hab).trans (nuclearClusterLabel_out b)))
  have hν : Function.Surjective ν := fun a => ⟨a.out, nuclearClusterLabel_out a⟩
  have hn : 0 < m.electrons := (m.positive i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m.charge j)) (Finset.mem_univ i))
  obtain ⟨L, _, hJoin⟩ := exists_multiCluster_fixedShape_connection_of_neutral_nonoptimal
    (ι := I) m ν hν hn Q hNeutral
  have hLevel' : fragmentThreshold (nuclearFragment m ν) Q m.electrons = c := hLevel
  refine ⟨L, fun Y W cY cW hSepY hSepW hY hW hEY hEW => ?_⟩
  have hPath := hJoin Y W cY cW hSepY hSepW hY hW
    (by rw [hLevel']; exact hEY) (by rw [hLevel']; exact hEW)
  apply (hPath.map (continuous_anchorConfiguration i)).mono
  rintro _ ⟨Z, hZ, rfl⟩
  rw [mem_setOf_eq, groundEnergy_anchorConfiguration]
  exact (show groundEnergy m Z < _ from hZ).le.trans_eq hLevel'

/-- The boundary shell connects near an equality boundary whose
neutral allocation lies strictly above the dissociation threshold. -/
theorem exists_multiClusterBoundaryPatch_of_neutral_nonoptimal
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun y => groundEnergy m y.val) c)
    (hBoundary : x ∉ range nuclearEmbedding)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c)
    (hNeutral : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons <
      ∑ a, fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) a) (Q a)
        (nuclearFragment m (nuclearClusterLabel x) a).electrons) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z :=
  exists_multiClusterBoundaryShellPatch_of_fixedShapeTargetConnection x hx hBoundary Q hQ
    (exists_anchored_multiCluster_fixedShape_connection_of_neutral_nonoptimal x Q
      (compactifiedCoulombSublevel_boundary_nontrivial_clusters hx hBoundary) hLevel hNeutral)

/-- It suffices to connect distant strict states at fixed shapes at
boundaries with at least three fragments and an optimal neutral allocation. -/
theorem conjecture12_of_multiCluster_neutralOptimal_fixedShape
    (hMulti : ∀ {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
      (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a)),
      (∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) →
      3 ≤ Fintype.card (NuclearClusterIndex x) →
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c →
      (∑ a, fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) a) (Q a)
        (nuclearFragment m (nuclearClusterLabel x) a).electrons) = c →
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
  have hCard := Fintype.one_lt_card_iff_nontrivial.mpr hNontrivial
  by_cases hTwo : Fintype.card (NuclearClusterIndex x) = 2
  · exact exists_twoClusterBoundaryPatch_at_equal_threshold x Q hQ hTwo hLevel
  · let ν := nuclearClusterLabel x
    have hThreshold : fragmentThreshold (nuclearFragment m ν) Q m.electrons ≤
        ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons :=
      dissociationThreshold_le_allocation
        (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j)) m.electrons
        (neutralFragmentAllocation m ν)
    rcases lt_or_eq_of_le hThreshold with hlt | heq
    · exact exists_multiClusterBoundaryPatch_of_neutral_nonoptimal x hx hBoundary Q hQ hLevel hlt
    · exact exists_multiClusterBoundaryShellPatch_of_fixedShapeTargetConnection x hx hBoundary Q hQ
        (hMulti x Q hQ (by omega) hLevel (heq.symm.trans hLevel))

end Isomerization
