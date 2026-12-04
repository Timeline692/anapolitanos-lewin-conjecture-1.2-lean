import Isomerization.AssignedPairInducedCross
import Isomerization.ClusterOccupationCoarsening
import Isomerization.ClusterProductPermutation

open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- The full fine assignment induced by the old pair's assignment and
the independent spectator's fixed label. -/
def closePairSpectatorFineAssignment (a b k : ι) (S : Finset (Fin n)) (τ : Fin S.card → Bool) : Fin n → ι :=
  fun i => if hi : i ∈ S then closePairFragmentLabel a b (τ (clusterInsideIndex S ⟨i, hi⟩)) else k

theorem closePairSpectatorFineAssignment_inside (a b k : ι) (S : Finset (Fin n)) (τ : Fin S.card → Bool)
    (i : Fin S.card) : closePairSpectatorFineAssignment a b k S τ ((clusterInsideIndex S).symm i).val =
      closePairFragmentLabel a b (τ i) := by
  simp only [closePairSpectatorFineAssignment, ((clusterInsideIndex S).symm i).property,
    dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem closePairSpectatorFineAssignment_outside (a b k : ι) (S : Finset (Fin n)) (τ : Fin S.card → Bool)
    {i : Fin n} (hi : i ∉ S) : closePairSpectatorFineAssignment a b k S τ i = k := by
  simp only [closePairSpectatorFineAssignment, dif_neg hi]

open private electronicClusterFinSplit_left_index electronicClusterFinSplit_right_index
  from Isomerization.ClusterProductPermutation in
/-- The original old assignment cell and independent spectator support
make exactly the fine assignment cell of the full grouped product. -/
theorem mem_closePairSpectatorFineAssignment_cell_of_split (a b k : ι) (c : ι → Spatial)
    (S : Finset (Fin n)) (τ : Fin S.card → Bool) (r : ℝ) (x : Positions n)
    (hL : (electronicClusterFinSplit S x).1 ∈ clusterAssignmentCell r (c ∘ closePairFragmentLabel a b) τ)
    (hR : ∀ j, dist ((electronicClusterFinSplit S x).2 j) (c k) < r) :
    x ∈ clusterAssignmentCell r c (closePairSpectatorFineAssignment a b k S τ) := by
  intro i
  by_cases hi : i ∈ S
  · let j := clusterInsideIndex S ⟨i, hi⟩
    have hj : (clusterInsideIndex S).symm j = ⟨i, hi⟩ := (clusterInsideIndex S).symm_apply_apply _
    have h := hL j
    rw [electronicClusterFinSplit_left_index, hj] at h
    simpa only [closePairSpectatorFineAssignment, dif_pos hi, Function.comp_apply] using h
  · let j := clusterOutsideIndex S ⟨i, hi⟩
    have hj : (clusterOutsideIndex S).symm j = ⟨i, hi⟩ := (clusterOutsideIndex S).symm_apply_apply _
    have h := hR j
    rw [electronicClusterFinSplit_right_index, hj] at h
    simpa only [closePairSpectatorFineAssignment_outside a b k S τ hi] using h

set_option maxHeartbeats 5400000 in
/-- The full fine assignment has the original pair counts and spectator
count exactly, with no reordering of the actual inside block. -/
theorem clusterAssignmentAllocation_closePairSpectatorFineAssignment [Fintype ι] [DecidableEq ι]
    {a b k : ι} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (hAll : ∀ i, i = a ∨ i = b ∨ i = k)
    (S : Finset (Fin n)) (τ : Fin S.card → Bool) (q : ElectronAllocation ι n)
    (hP : ∀ j, (clusterAssignmentAllocation τ).val j = q.val (closePairFragmentLabel a b j))
    (hS : n - S.card = q.val k) : clusterAssignmentAllocation (closePairSpectatorFineAssignment a b k S τ) = q := by
  let σ := closePairSpectatorFineAssignment a b k S τ
  let g (j : ι) (i : Fin n) : ℕ := if σ i = j then 1 else 0
  let e : (Fin S.card ⊕ Fin (n - S.card)) ≃ Fin n :=
    ((clusterInsideIndex S).symm.sumCongr (clusterOutsideIndex S).symm).trans
      (Equiv.sumCompl (fun i : Fin n => i ∈ S))
  have hsum (j : ι) : (∑ i, g j i) = (∑ i : Fin S.card, g j ((clusterInsideIndex S).symm i).val) +
      ∑ i : Fin (n - S.card), g j ((clusterOutsideIndex S).symm i).val := by
    calc
      _ = ∑ t : Fin S.card ⊕ Fin (n - S.card), g j (e t) := (Equiv.sum_comp e (g j)).symm
      _ = _ := by rw [Fintype.sum_sum_type]; rfl
  apply Subtype.ext
  funext j
  rw [clusterAssignmentAllocation_apply, Finset.card_filter]
  change (∑ i, g j i) = q.val j
  rw [hsum]
  have hIn : ∀ i : Fin S.card, g j ((clusterInsideIndex S).symm i).val =
      if closePairFragmentLabel a b (τ i) = j then 1 else 0 := by
    intro i
    simp only [g, σ, closePairSpectatorFineAssignment_inside]
  have hOut : ∀ i : Fin (n - S.card), g j ((clusterOutsideIndex S).symm i).val = if k = j then 1 else 0 := by
    intro i
    simp only [g, σ, closePairSpectatorFineAssignment_outside a b k S τ ((clusterOutsideIndex S).symm i).property]
  simp only [hIn, hOut]
  rcases hAll j with hj | hj | hj
  · subst j
    simp only [if_neg hak.symm, Finset.sum_const_zero, add_zero]
    have hP' : (clusterAssignmentAllocation τ).val false = q.val a := hP false
    rw [← hP', clusterAssignmentAllocation_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases τ i <;> simp [closePairFragmentLabel, hab.symm]
  · subst j
    simp only [if_neg hbk.symm, Finset.sum_const_zero, add_zero]
    have hP' : (clusterAssignmentAllocation τ).val true = q.val b := hP true
    rw [← hP', clusterAssignmentAllocation_apply, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases τ i <;> simp [closePairFragmentLabel, hab]
  · subst j
    have hZero (i) : closePairFragmentLabel a b (τ i) ≠ k := by
      cases τ i <;> simp [closePairFragmentLabel, hak, hbk]
    simp only [hZero, if_false, if_true, Finset.sum_const_zero, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact hS

end Isomerization
