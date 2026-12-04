import Isomerization.CompactComponentSeparation

open Set

noncomputable section
namespace Isomerization

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- A pair of compact labels can be joined in the covering graph either
by overlap or by reaching the same connected component of the core. -/
def CompactCoverAdjacent (C : Set X) (labels : ι → Set X) (i j : ι) : Prop :=
  (labels i ∩ labels j).Nonempty ∨
    ∃ x y : C, x.val ∈ labels i ∧ y.val ∈ labels j ∧ y ∈ connectedComponent x

/-- A finite compact cover of a connected set away from a compact core has
a finite route between any two inhabited labels, allowing the connected
components of the core as well as direct overlaps as edges. -/
theorem reflTransGen_compactCoverAdjacent [Finite ι] {K C : Set X}
    (hK : IsPreconnected K) (hC : IsCompact C) (labels : ι → Set X)
    (hLabel : ∀ i, IsCompact (labels i)) (hLabelK : ∀ i, labels i ⊆ K)
    (hCover : K ⊆ C ∪ ⋃ i, labels i) {i j : ι}
    (hi : (labels i).Nonempty) (hj : (labels j).Nonempty) :
    Relation.ReflTransGen (CompactCoverAdjacent C labels) i j := by
  classical
  by_contra hNot
  let Reach := {l | Relation.ReflTransGen (CompactCoverAdjacent C labels) i l}
  let L := ⋃ l ∈ Reach, labels l
  let R := ⋃ l ∈ Reachᶜ, labels l
  have hL : IsCompact L := (Set.toFinite Reach).isCompact_biUnion fun l _ => hLabel l
  have hR : IsCompact R := (Set.toFinite Reachᶜ).isCompact_biUnion fun l _ => hLabel l
  have hLR : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR => by
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp hxL
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hxR
    exact hr (Relation.ReflTransGen.tail hl (Or.inl ⟨x, hxl, hxr⟩))
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let L₀ : Set C := Subtype.val ⁻¹' L
  let R₀ : Set C := Subtype.val ⁻¹' R
  have hL₀ : IsCompact L₀ := (hL.isClosed.preimage continuous_subtype_val).isCompact
  have hR₀ : IsCompact R₀ := (hR.isClosed.preimage continuous_subtype_val).isCompact
  have hComp (x : C) (hx : x ∈ L₀) : Disjoint R₀ (connectedComponent x) :=
    Set.disjoint_left.mpr fun y hy hyComp => by
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.mp (show x.val ∈ L from hx)
      obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.mp (show y.val ∈ R from hy)
      exact hr (Relation.ReflTransGen.tail hl (Or.inr ⟨x, y, hxl, hyr, hyComp⟩))
  obtain ⟨U, hU, hLU, hRU⟩ := exists_isClopen_separator_of_disjoint_components hL₀ hR₀ hComp
  let A : Set X := L ∪ Subtype.val '' U
  let B : Set X := R ∪ Subtype.val '' Uᶜ
  have hAClosed : IsClosed A := (hL.union (hU.isClosed.isCompact.image continuous_subtype_val)).isClosed
  have hBClosed : IsClosed B := (hR.union (hU.isOpen.isClosed_compl.isCompact.image continuous_subtype_val)).isClosed
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro x (hxL | ⟨a, ha, rfl⟩) (hxR | ⟨b, hb, hbEq⟩)
    · exact Set.disjoint_left.mp hLR hxL hxR
    · apply hb
      apply hLU
      change b.val ∈ L
      rwa [hbEq]
    · exact Set.disjoint_left.mp hRU (show a ∈ R₀ from hxR) ha
    · have hEq : b = a := Subtype.ext hbEq
      exact hb (hEq.symm ▸ ha)
  have hCoverAB : K ⊆ A ∪ B := by
    intro x hx
    rcases hCover hx with hxC | hxLab
    · let a : C := ⟨x, hxC⟩
      by_cases ha : a ∈ U
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hxLab
      by_cases hRe : l ∈ Reach
      · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨l, hRe, hl⟩))
      · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨l, hRe, hl⟩))
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  have hxA : (K ∩ A).Nonempty := ⟨x, hLabelK i hx,
    Or.inl (mem_iUnion₂.mpr ⟨i, Relation.ReflTransGen.refl, hx⟩)⟩
  have hyB : (K ∩ B).Nonempty := ⟨y, hLabelK j hy, Or.inl (mem_iUnion₂.mpr ⟨j, hNot, hy⟩)⟩
  obtain ⟨r, _, hrA, hrB⟩ := isPreconnected_closed_iff.mp hK A B hAClosed hBClosed hCoverAB hxA hyB
  exact Set.disjoint_left.mp hAB hrA hrB

end Isomerization
