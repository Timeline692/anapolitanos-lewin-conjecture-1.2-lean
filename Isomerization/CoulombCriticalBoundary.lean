import Isomerization.CoulombBoundaryApproximation
import Isomerization.CoulombSubcriticalBoundaryPatch

open Set

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4200000 in
/-- For Conjecture 1.2 it suffices to prove the local boundary splice
at dissociation limits whose threshold is exactly the critical level. -/
theorem conjecture12_of_boundary_splices_at_equal_threshold
    (splice : ∀ (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m),
      IsLocalMin (groundEnergy m) a → IsLocalMin (groundEnergy m) b →
      max (groundEnergy m a) (groundEnergy m b) < mountainPass (groundEnergy m) a b →
      let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
      let c := mountainPass energy (anchorConfiguration i a) (anchorConfiguration i b)
      ∀ x ∈ compactifiedSublevel nuclearEmbedding energy c, x ∉ range nuclearEmbedding →
        ∀ Q : ∀ d, Configuration (nuclearFragment m (nuclearClusterLabel x) d),
          (∀ d j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) d j, d.out) = ↑((Q d).val j)) →
          fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c →
          ∃ O : Set (NuclearCompactification m i), IsOpen O ∧ x ∈ O ∧
            ∀ y ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
              ∀ z ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
                JoinedIn (nuclearEmbedding '' {q | energy q ≤ c}) y z) :
    conjecture12 := by
  apply conjecture12_of_critical_boundary_splices
  intro m i a b ha hb hGap energy c x hx hBoundary
  obtain ⟨Q, hQ, hThreshold⟩ := exists_compactifiedCoulombSublevel_cluster_threshold_le hx
  rcases lt_or_eq_of_le hThreshold with hlt | heq
  · exact exists_coulombSubcriticalBoundaryPatch_image x Q hQ hlt
  · exact splice m i a b ha hb hGap x hx hBoundary Q hQ heq

end Isomerization
