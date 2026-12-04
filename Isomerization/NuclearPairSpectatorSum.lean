import Isomerization.MultiClusterSubsetSpectatorPathLift

open scoped BigOperators

namespace Isomerization

set_option warningAsError true

/-- Summing the two distinct pair labels and their original spectator
labels is summing once over all labels. -/
theorem sum_pair_and_spectators {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (f : ι → G) {a b : ι} (hab : a ≠ b) :
    f a + f b + (∑ j : NuclearSubsetSpectator ({a, b} : Finset ι), f j.val) = ∑ j, f j := by
  have hRest : (∑ j ∈ Finset.univ \ ({a, b} : Finset ι), f j) =
      ∑ j : NuclearSubsetSpectator ({a, b} : Finset ι), f j.val :=
    Finset.sum_subtype (Finset.univ \ ({a, b} : Finset ι)) (by simp) f
  rw [← hRest, ← Finset.sum_pair hab, add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ _)

end Isomerization
