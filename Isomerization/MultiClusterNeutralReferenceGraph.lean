import Isomerization.ClosePairNeutralStrictTemplate
import Isomerization.ClosePairReferenceConnectivity
import Isomerization.MultiClusterNeutralReferenceFamily

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 6500000 in
/-- Reversing the order of the two labels does not change the component
of the physical references. Both references are reached from one layout
of the same unordered, strictly bound pair. -/
theorem joinedIn_neutralPairReference_swap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {γ G B : ℝ} (F : NeutralPairReferenceFamily m ν Q γ G B) {a b : ι} (hab : a ≠ b) :
    JoinedIn {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
      (F.reference a b hab) (F.reference b a hab.symm) := by
  obtain ⟨R, hR⟩ := F.reachable a b hab
  obtain ⟨R', hR'⟩ := F.reachable b a hab.symm
  obtain ⟨Y, c, hY, hDist, hStrict⟩ := exists_inducedClosePair_neutral_strict_template
    m ν hν Q hab hOpt (max 1 (max R R'))
  let r := dist (c a) (c b)
  have hr : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hDist)
  have hAB : ({b, a} : Finset ι) = {a, b} := Finset.pair_comm b a
  have hStrict' : groundEnergy (nuclearSubset m ν {b, a}) (nuclearSubsetConfiguration m Y ν {b, a}) <
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons +
        fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons := by
    rw [hAB, add_comm]
    exact hStrict
  obtain ⟨L, _, hJoin⟩ := hR Y c hY ((le_max_left _ _).trans ((le_max_right _ _).trans hDist)) hStrict
  have hDist' : R' ≤ dist (c b) (c a) := by
    rw [dist_comm (c b) (c a)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hDist)
  obtain ⟨L', _, hJoin'⟩ := hR' Y c hY hDist' hStrict'
  let g := (max L L' + ‖c a‖) / r
  obtain ⟨W, d, hW, hCore, hd, _, hClear, _⟩ :=
    exists_neutralPair_fullLayout_with_spectatorClearance m ν Q hab hOpt Y c hY g hStrict
  have hBudget : max L L' + ‖d a‖ ≤ g * r := by
    rw [hd]
    exact (div_le_iff₀ hr).mp le_rfl
  have hFar := areRemoteSpectatorSites_of_pairClearance hClear hBudget
  have hFarL : AreRemoteSpectatorSites ({a, b} : Finset ι) L d :=
    ⟨fun j => (le_max_left _ _).trans (hFar.1 j), fun _ _ h => (le_max_left _ _).trans (hFar.2 h)⟩
  have hFarL' : AreRemoteSpectatorSites ({b, a} : Finset ι) L' d := by
    rw [hAB]
    exact ⟨fun j => (le_max_right _ _).trans (hFar.1 j), fun _ _ h => (le_max_right _ _).trans (hFar.2 h)⟩
  have hCore' : nuclearSubsetConfiguration m W ν {b, a} = nuclearSubsetConfiguration m Y ν {b, a} := by
    rw [hAB]
    exact hCore
  exact (hJoin W d hW hCore hFarL).symm.trans (hJoin' W d hW hCore' hFarL')

/-- A switch away from a chosen pair within each triple connects the
whole labelled reference family. The next pair may retain either
member of the incoming pair. -/
theorem joinedIn_neutralPairReference_of_three_switches
    {ι X : Type*} [TopologicalSpace X] {S : Set X}
    (ref : ∀ (a b : ι), a ≠ b → X)
    (hMem : ∀ a b h, ref a b h ∈ S)
    (hSwap : ∀ a b (hab : a ≠ b), JoinedIn S (ref a b hab) (ref b a hab.symm))
    (hSwitch : ∀ a b k (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k),
      JoinedIn S (ref a b hab) (ref a k hak) ∨ JoinedIn S (ref a b hab) (ref b k hbk)) :
    ∀ a b c d (hab : a ≠ b) (hcd : c ≠ d), JoinedIn S (ref a b hab) (ref c d hcd) := by
  apply joinedIn_closePair_references_of_shared_label ref hSwap
  intro a b c hab hac
  by_cases hbc : b = c
  · subst c
    exact JoinedIn.refl (hMem a b hab)
  rcases hSwitch a b c hab hac hbc with h | h
  · exact h
  rcases hSwitch a c b hac hab (Ne.symm hbc) with h' | h'
  · exact h'.symm
  exact h.trans ((hSwap b c hbc).trans h'.symm)

end Isomerization
