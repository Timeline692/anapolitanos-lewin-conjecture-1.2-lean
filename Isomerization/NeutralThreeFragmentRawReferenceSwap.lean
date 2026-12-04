import Isomerization.NeutralThreeFragmentRawReference
import Isomerization.FineOccupationRelabel

open Set
open scoped ContDiff

noncomputable section
namespace Isomerization

private def oldPairBoolSwap : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- Swapping the old fragments and complementing their internal labels
leaves the full electronic assignment exactly the same. -/
theorem closePairSpectatorFineAssignment_swap_old_pair
    {ι : Type*} {n : ℕ} (i j k : ι) (S : Finset (Fin n)) (τ : Fin S.card → Bool) :
    closePairSpectatorFineAssignment j i k S (Bool.not ∘ τ) = closePairSpectatorFineAssignment i j k S τ := by
  funext l
  unfold closePairSpectatorFineAssignment
  split
  · rename_i hl
    simp only [Function.comp_apply]
    cases τ (clusterInsideIndex S ⟨l, hl⟩) <;> rfl
  · rfl

/-- The old-pair count and the internally labelled neutral counts survive
the simultaneous swap of fragments and Bool assignment. -/
theorem closePairRawReference_counts_swap
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι) (i j : ι)
    (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool) (q : ElectronAllocation ι m.electrons)
    (hS : S.card = (nuclearSubset m ν {i, j}).electrons)
    (hCounts : ∀ a, (clusterAssignmentAllocation τ).val a = q.val (closePairFragmentLabel i j a)) :
    S.card = (nuclearSubset m ν {j, i}).electrons ∧
      ∀ a, (clusterAssignmentAllocation (Bool.not ∘ τ)).val a = q.val (closePairFragmentLabel j i a) := by
  refine ⟨by simpa only [Finset.pair_comm j i] using hS, ?_⟩
  intro a
  have hAlloc : clusterAssignmentAllocation (Bool.not ∘ τ) =
      relabelFineOccupation oldPairBoolSwap (clusterAssignmentAllocation τ) :=
    clusterAssignmentAllocation_relabelFineOccupation oldPairBoolSwap τ
  rw [hAlloc]
  change (clusterAssignmentAllocation τ).val (!a) = q.val (closePairFragmentLabel j i a)
  rw [hCounts]
  cases a <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
/-- Either old constituent can be named first at the exact same contact.
The full trial, old representative, energies, and nuclear geometry agree. -/
theorem neutralThreeRawReferenceAt_swap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (i j k : ι) (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool)
    (δ z : ℝ) (b : ι) (W : Configuration m) (d : ι → Spatial)
    (h : NeutralThreeRawReferenceAt m ν Q i j k S τ δ z b W d) :
    NeutralThreeRawReferenceAt m ν Q j i k S (Bool.not ∘ τ) δ z b W d := by
  let c := d ∘ closePairFragmentLabel i j
  let q := clusterAssignmentAllocation τ
  have hCentres : d ∘ closePairFragmentLabel j i = c ∘ oldPairBoolSwap := by
    funext a
    cases a <;> rfl
  have hAlloc : clusterAssignmentAllocation (Bool.not ∘ τ) = relabelFineOccupation oldPairBoolSwap q :=
    clusterAssignmentAllocation_relabelFineOccupation oldPairBoolSwap τ
  have hCell : clusterAssignmentCell (z / 32) (d ∘ closePairFragmentLabel j i) (Bool.not ∘ τ) =
      clusterAssignmentCell (z / 32) c τ := by
    rw [hCentres]
    exact clusterAssignmentCell_relabelFineOccupation oldPairBoolSwap c τ (z / 32)
  have hSector : clusterOccupationSector (z / 32) (d ∘ closePairFragmentLabel j i)
      (clusterAssignmentAllocation (Bool.not ∘ τ)) = clusterOccupationSector (z / 32) c q := by
    rw [hCentres, hAlloc, clusterOccupationSector_relabelFineOccupation]
  have hAssignment := closePairSpectatorFineAssignment_swap_old_pair i j k S τ
  obtain ⟨hb, hW, hDist, hTouch, hFar, hNuc, hCount, hSplit, u, v, hRaw, hSupp, hv, hvE, hvSupp,
    hu, huM, huSupp, old, hOldM, hSame, hOld, hOldSupp, hRep⟩ := h
  refine ⟨hb.symm, hW, (dist_comm _ _).trans hDist, hTouch, hFar, hNuc, ?_, ?_,
    u, v, hRaw, ?_, hv, hvE, hvSupp, hu, huM, ?_, old, hOldM, ?_, ?_, ?_, ?_⟩
  · rwa [hAssignment]
  · rwa [hAssignment]
  · rwa [hAssignment]
  · rwa [hCell]
  · rwa [Finset.pair_comm j i]
  · rwa [Finset.pair_comm j i, add_comm
      (fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
      (fragmentGroundEnergy (nuclearFragment m ν i) (Q i) (nuclearFragment m ν i).electrons)]
  · rwa [hSector]
  · rw [hCentres, hAlloc]
    exact hRep.trans (normalizedOccupationRepresentative_relabelFineOccupation oldPairBoolSwap c q τ
      (z / 32) (formCoreToClosure S.card old)).symm

end Isomerization
