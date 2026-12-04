import Isomerization.MultiClusterNeutralBoundary
import Isomerization.MultiClusterIonicBoundary
import Isomerization.BoundedCoulombConjecture

open Filter Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9500000 in
/-- Every boundary point of a compactified Coulomb sublevel is approached
by finite configurations in the strict sublevel, even at equality with
its dissociation threshold. The internal shapes of the labelled limiting
fragments can be held fixed. -/
theorem compactifiedCoulombSublevel_boundary_mem_strictClosure
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c)
    (hBoundary : x ∉ range nuclearEmbedding) :
    x ∈ closure (nuclearEmbedding '' {q : AnchoredConfiguration m i | groundEnergy m q.val < c}) := by
  obtain ⟨Q, hQ, hThreshold⟩ := exists_compactifiedCoulombSublevel_cluster_threshold_le hx
  let ν := nuclearClusterLabel x
  have hAtThreshold : x ∈ closure (nuclearEmbedding '' {q : AnchoredConfiguration m i |
      groundEnergy m q.val < fragmentThreshold (nuclearFragment m ν) Q m.electrons}) := by
    rcases strictNeutral_or_exists_optimalAllocation_oppositeCharges m ν Q with hNeutral | hIonic
    · letI := compactifiedCoulombSublevel_boundary_nontrivial_clusters hx hBoundary
      obtain ⟨a, b, hab⟩ := exists_pair_ne (NuclearClusterIndex x)
      exact multiClusterBoundary_mem_strictClosure_of_strictlyNeutral x Q hQ a b hab hNeutral
    · obtain ⟨q, hOpt, a, b, ha, hb⟩ := hIonic
      exact multiClusterBoundary_mem_strictClosure_of_oppositeCharges x Q hQ q hOpt a b ha hb
  exact closure_mono (image_mono fun q hq => hq.trans_le hThreshold) hAtThreshold

/-- The strict approximants also give the closure input at the closed
level required by the compactification argument. -/
theorem compactifiedCoulombSublevel_boundary_mem_closure
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c)
    (hBoundary : x ∉ range nuclearEmbedding) :
    x ∈ closure (nuclearEmbedding '' {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}) := by
  have hSubset : {q : AnchoredConfiguration m i | groundEnergy m q.val < c} ⊆
      {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c} := by
    intro q hq
    exact (show groundEnergy m q.val < c from hq).le
  exact closure_mono (image_mono hSubset) (compactifiedCoulombSublevel_boundary_mem_strictClosure hx hBoundary)

/-- Only the local boundary splice condition is needed to obtain
bounded minimizing paths for the concrete Coulomb energy. -/
theorem coulomb_bounded_minmax_sequence_of_boundary_splices
    (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m) :
    let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
    let c := mountainPass energy (anchorConfiguration i a) (anchorConfiguration i b)
    (∀ x ∈ compactifiedSublevel nuclearEmbedding energy c, x ∉ range nuclearEmbedding →
      ∃ O : Set (NuclearCompactification m i), IsOpen O ∧ x ∈ O ∧
        ∀ y ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
          ∀ z ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
            JoinedIn (nuclearEmbedding '' {q | energy q ≤ c}) y z) →
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight (groundEnergy m) (paths n))
        atTop (nhds (mountainPass (groundEnergy m) a b)) ∧
      ∃ R : ℝ, ∀ n t j, ‖(paths n t).val j‖ ≤ R := by
  intro energy c hPatch
  apply coulomb_bounded_minmax_sequence_of_boundary_neighbourhoods m i a b ?_ hPatch
  intro x hx hBoundary
  exact compactifiedCoulombSublevel_boundary_mem_closure hx hBoundary

/-- The exact statement of Conjecture 1.2 follows from the local Coulomb
boundary splice at the critical level. -/
theorem conjecture12_of_critical_boundary_splices
    (splice : ∀ (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m),
      IsLocalMin (groundEnergy m) a → IsLocalMin (groundEnergy m) b →
      max (groundEnergy m a) (groundEnergy m b) < mountainPass (groundEnergy m) a b →
      let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
      let c := mountainPass energy (anchorConfiguration i a) (anchorConfiguration i b)
      ∀ x ∈ compactifiedSublevel nuclearEmbedding energy c, x ∉ range nuclearEmbedding →
        ∃ O : Set (NuclearCompactification m i), IsOpen O ∧ x ∈ O ∧
          ∀ y ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
            ∀ z ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
              JoinedIn (nuclearEmbedding '' {q | energy q ≤ c}) y z) :
    conjecture12 := by
  apply conjecture12_of_anchored_compact_critical_witnesses
  intro m i a b ha hb hGap
  let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
  letI : CompactSpace (NuclearCompactification m i) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have he : Continuous energy := (groundEnergy_continuous m).comp continuous_subtype_val
  obtain ⟨K, hKComp, hKConn, hKLevel, haK, hbK⟩ :=
    compactConnectedIn_of_boundary_neighbourhoods_without_local_connectedness
      (nuclearEmbedding_isOpenEmbedding m i) he
      (anchoredConfiguration_joined i (anchorConfiguration i a) (anchorConfiguration i b))
      (fun _ hx hBoundary => compactifiedCoulombSublevel_boundary_mem_closure hx hBoundary)
      (splice m i a b ha hb hGap)
  exact ⟨K, hKComp, hKConn, haK, hbK, by
    simpa only [energy, mountainPass_anchorConfiguration] using hKLevel⟩

end Isomerization
