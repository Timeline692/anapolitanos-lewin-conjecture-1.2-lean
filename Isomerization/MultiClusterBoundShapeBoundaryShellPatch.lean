import Isomerization.MultiClusterBoundaryShellPatch
import Isomerization.MultiClusterFixedShapeBinding

open Set

noncomputable section
namespace Isomerization

/-- The physical local boundary splice follows from a strict target-shape
connection. Arbitrary close shapes have a bound trial below their own
threshold by the optimal-allocation pair binding construction. -/
theorem exists_multiClusterBoundaryShellPatch_of_fixedShapeTargetConnection
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun y => groundEnergy m y.val) c)
    (hBoundary : x ∉ range nuclearEmbedding)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hTarget : let ν := nuclearClusterLabel x
      ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : NuclearClusterIndex x → Spatial),
        Pairwise (fun a b => L ≤ dist (cY a) (cY b)) →
        Pairwise (fun a b => L ≤ dist (cW a) (cW b)) →
        (Y, cY) ∈ fixedShapeCentreLayouts m ν Q →
        (W, cW) ∈ fixedShapeCentreLayouts m ν Q →
        groundEnergy m Y < c → groundEnergy m W < c →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
          (anchorConfiguration i Y) (anchorConfiguration i W)) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  letI : Nontrivial (NuclearClusterIndex x) :=
    compactifiedCoulombSublevel_boundary_nontrivial_clusters hx hBoundary
  apply exists_multiClusterBoundaryShellPatch_of_targetConnection x hx hBoundary Q hQ ?_ hTarget
  intro ν P _
  exact exists_labelled_fixedShape_binding m (nuclearClusterLabel x)
    (fun a => ⟨a.out, nuclearClusterLabel_out a⟩) P

end Isomerization
