import Isomerization.OccupationGroundEnergySelection

open scoped BigOperators

noncomputable section
namespace Isomerization

private def boolAllocationIndexEquiv {n : ℕ} (q : ElectronAllocation Bool n) :
    (Fin (q.val false) ⊕ Fin (q.val true)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr ((add_comm _ _).trans (by simpa only [Fintype.sum_bool] using q.property)))

/-- In the canonical labeling, the first block of electron indices belongs
to the false fragment and the second block belongs to the true fragment. -/
def boolClusterAssignment {n : ℕ} (q : ElectronAllocation Bool n) (i : Fin n) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) ((boolAllocationIndexEquiv q).symm i)

theorem clusterAssignmentAllocation_boolClusterAssignment {n : ℕ} (q : ElectronAllocation Bool n) :
    clusterAssignmentAllocation (boolClusterAssignment q) = q := by
  apply Subtype.ext
  funext a
  rw [clusterAssignmentAllocation_apply, Finset.card_filter]
  let e := boolAllocationIndexEquiv q
  let f (i : Fin n) : ℕ := if boolClusterAssignment q i = a then 1 else 0
  have heval (i : Fin (q.val false) ⊕ Fin (q.val true)) :
      boolClusterAssignment q (e i) = Sum.elim (fun _ => false) (fun _ => true) i := by
    change Sum.elim (fun _ => false) (fun _ => true) (e.symm (e i)) = _
    rw [e.symm_apply_apply]
  change (∑ i, f i) = q.val a
  rw [← e.sum_comp f, Fintype.sum_sum_type]
  simp only [f, heval, Sum.elim_inl, Sum.elim_inr]
  cases a <;> simp

/-- A fragment with at least one nucleus has a positive neutral electron count,
because all nuclear charges are positive. -/
theorem nuclearFragment_electrons_pos_of_nuclei_pos {ι : Type*}
    (m : Molecule) (ν : Fin m.nuclei → ι) (a : ι)
    (ha : 0 < (nuclearFragment m ν a).nuclei) :
    0 < (nuclearFragment m ν a).electrons := by
  let M := nuclearFragment m ν a
  let i : Fin M.nuclei := ⟨0, ha⟩
  change 0 < ∑ j, M.charge j
  exact (M.positive i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (M.charge j)) (Finset.mem_univ i))

/-- Both nonempty nuclear fragments give positive split sizes for the
canonical neutral assignment used in the product and Schur estimates. -/
theorem exists_neutralClusterAssignment
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (h₁ : 0 < (nuclearFragment m ν false).nuclei)
    (h₂ : 0 < (nuclearFragment m ν true).nuclei) :
    ∃ σ : Fin m.electrons → Bool,
      clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      0 < m.electrons ∧
      let S := electronicRegionIndices (some ∘ σ) false
      0 < S.card ∧ 0 < m.electrons - S.card ∧
      S.card = (nuclearFragment m ν false).electrons ∧
      m.electrons - S.card = (nuclearFragment m ν true).electrons := by
  let q := neutralFragmentAllocation m ν
  let σ := boolClusterAssignment q
  have hσ : clusterAssignmentAllocation σ = q := clusterAssignmentAllocation_boolClusterAssignment q
  obtain ⟨hCard₁, hCard₂⟩ := twoFragment_assignment_cards σ q hσ (electronicRegionIndices (some ∘ σ) false) rfl
  have hPos₁ := nuclearFragment_electrons_pos_of_nuclei_pos m ν false h₁
  have hPos₂ := nuclearFragment_electrons_pos_of_nuclei_pos m ν true h₂
  have hSum := q.property
  rw [Fintype.sum_bool] at hSum
  have hPos : 0 < m.electrons := hSum ▸ Nat.add_pos_left hPos₂ _
  exact ⟨σ, hσ, hPos, hCard₁.symm ▸ hPos₁, hCard₂.symm ▸ hPos₂, hCard₁, hCard₂⟩

end Isomerization
