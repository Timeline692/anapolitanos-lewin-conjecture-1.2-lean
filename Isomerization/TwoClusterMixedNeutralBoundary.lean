import Isomerization.GroundMixedNeutralRayBinding
import Isomerization.TwoClusterNeutralBoundary

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- A two-cluster boundary point with strictly minimizing neutral allocation
is approached by configurations with energy below its dissociation threshold.
Both internal shapes, including their orientations, are preserved. -/
theorem twoClusterBoundary_mem_strictClosure_of_strictly_neutral
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z hStrict
  obtain ⟨σ, hσ, e, R, _, hBind⟩ :=
    exists_neutralMolecular_mixedProduct_unrotated_rayBinding m ν Z
      (relabelNuclearCluster_nuclei_pos x ξ false) (relabelNuclearCluster_nuclei_pos x ξ true) hStrict
  exact twoClusterBoundary_mem_strictClosure_of_neutral_rayBinding x Q hQ ξ σ e R hσ hStrict hBind

end Isomerization
