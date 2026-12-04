import Isomerization.FixedShapeSubsetProjections
import Isomerization.NuclearPairSpectatorSum
import Isomerization.MultiClusterContactSpectatorParking
import Isomerization.SeparatedPairCentrePath

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 7500000 in
/-- Keep the actual strict neutral pair at its old geometry and place
the other original fragments sufficiently far away. The full layout
is strictly below the full neutral threshold, with arbitrary nonpair
separation ratio. -/
theorem exists_neutralPair_fullLayout_with_spectatorClearance
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (Y : Configuration m) (c : ι → Spatial) (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (G : ℝ) :
    let M := nuclearSubset m ν {a, b}
    let E := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    groundEnergy M (nuclearSubsetConfiguration m Y ν {a, b}) < E →
    ∃ W : Configuration m, ∃ d : ι → Spatial,
      (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
      nuclearSubsetConfiguration m W ν {a, b} = nuclearSubsetConfiguration m Y ν {a, b} ∧
      d a = c a ∧ d b = c b ∧
      d ∈ separatedPairCentreLayouts a b (dist (c a) (c b)) G ∧
      groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  intro M E hPair
  let A : Finset ι := {a, b}
  let P := nuclearSubsetConfiguration m Y ν A
  let Z (j : NuclearSubsetSpectator A) := Q j.val
  let n (j : ι) := (nuclearFragment m ν j).electrons
  let ns (j : NuclearSubsetSpectator A) := n j.val
  have hCount : M.electrons + ∑ j, ns j = m.electrons := by
    rw [nuclearSubsetPair_electrons_eq m ν hab]
    exact (sum_pair_and_spectators n hab).trans (sum_nuclearFragment_electrons m ν)
  have hLevel : E + (∑ j : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν j.val) (Z j) (ns j)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons :=
    (sum_pair_and_spectators (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (n j)) hab).trans hOpt
  obtain ⟨L, hL, hLift⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A (fun _ : Unit => P) continuous_const Z M.electrons ns hCount E
      (fun _ => by rwa [fragmentGroundEnergy_neutral])
  let B := max (L + ‖c a‖) (G * dist (c a) (c b))
  obtain ⟨site, hFar, hSep⟩ := exists_far_spectator_target_sites (κ := NuclearSubsetSpectator A) (c a) (c b) B
  have hBL : L ≤ B := (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  have hNorm (j : NuclearSubsetSpectator A) : L ≤ ‖site j‖ := by
    have hTri := dist_triangle (site j) (0 : Spatial) (c a)
    rw [dist_zero_right, dist_zero_left] at hTri
    have hSepA := (le_max_left _ _).trans (hFar j).1
    linarith only [hTri, hSepA]
  obtain ⟨F, _, hCore, hZ, hEnergy⟩ := hLift site hNorm (fun _ _ h => hBL.trans (hSep h))
  let W := F ()
  let d (j : ι) := if h : j ∈ A then c j else site ⟨j, h⟩
  have ha : d a = c a := dif_pos (by simp [A])
  have hb : d b = c b := dif_pos (by simp [A])
  have hW : (W, d) ∈ fixedShapeCentreLayouts m ν Q := by
    apply fixedShapeCentreLayouts_of_nuclearSubsetProjections m ν A Q hY (hCore ())
      (fun j hj => dif_pos hj)
    intro j
    change nuclearFragmentConfiguration m W ν j.val = translate (nuclearFragment m ν j.val) (d j.val) (Q j.val)
    rw [show d j.val = site j from dif_neg j.property]
    exact hZ () j
  refine ⟨W, d, hW, hCore (), ha, hb, ?_, (hEnergy ()).trans_eq hLevel⟩
  refine ⟨by rw [ha, hb], fun j k hjk h₁ h₂ => ?_⟩
  have hGB : G * dist (c a) (c b) ≤ B := le_max_right _ _
  by_cases hj : j ∈ A
  · by_cases hk : k ∈ A
    · have hj' : j = a ∨ j = b := by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hj
      have hk' : k = a ∨ k = b := by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hk
      rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl
      · exact (hjk rfl).elim
      · exact (h₁ rfl).elim
      · exact (h₂ rfl).elim
      · exact (hjk rfl).elim
    · rw [show d k = site ⟨k, hk⟩ from dif_neg hk, dist_comm (d j) (site ⟨k, hk⟩)]
      have hj' : j = a ∨ j = b := by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hj
      rcases hj' with rfl | rfl
      · rw [ha]; exact hGB.trans (hFar ⟨k, hk⟩).1
      · rw [hb]; exact hGB.trans (hFar ⟨k, hk⟩).2
  by_cases hk : k ∈ A
  · rw [show d j = site ⟨j, hj⟩ from dif_neg hj]
    have hk' : k = a ∨ k = b := by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · rw [ha]; exact hGB.trans (hFar ⟨j, hj⟩).1
    · rw [hb]; exact hGB.trans (hFar ⟨j, hj⟩).2
  rw [show d j = site ⟨j, hj⟩ from dif_neg hj, show d k = site ⟨k, hk⟩ from dif_neg hk]
  exact hGB.trans (hSep (fun h => hjk (congrArg Subtype.val h)))

end Isomerization
