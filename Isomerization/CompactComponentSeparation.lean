import Mathlib.Topology.Separation.Regular

open Set

namespace Isomerization

/-- If no connected component of a compact Hausdorff space meets both
compact sets, a clopen subset separates the two sets. -/
theorem exists_isClopen_separator_of_disjoint_components
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hDisjoint : ∀ x ∈ A, Disjoint B (connectedComponent x)) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint B U := by
  classical
  have hPoint (x : A) : ∃ U : Set X, IsClopen U ∧ x.val ∈ U ∧ Disjoint B U := by
    have hD := hDisjoint x.val x.property
    rw [connectedComponent_eq_iInter_isClopen x.val, disjoint_iff_inter_eq_empty] at hD
    obtain ⟨t, ht⟩ := hB.elim_finite_subfamily_closed _
      (fun s : {s : Set X // IsClopen s ∧ x.val ∈ s} => s.property.1.isClosed) hD
    refine ⟨⋂ i ∈ t, i.val, isClopen_biInter_finset (fun i _ => i.property.1), ?_, ?_⟩
    · exact mem_iInter₂.mpr fun i _ => i.property.2
    · exact disjoint_iff_inter_eq_empty.mpr ht
  choose V hV hMem hAvoid using hPoint
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover V (fun x => (hV x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem ⟨x, hx⟩⟩)
  refine ⟨⋃ i ∈ s, V i, isClopen_biUnion_finset (fun i _ => hV i), hs, ?_⟩
  exact disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun _ => hAvoid i

end Isomerization
