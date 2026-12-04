import Isomerization.BoundedApproximateMinimax
import Isomerization.CompactBoundaryCover

open Set Filter

noncomputable section
namespace Isomerization

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]

private theorem compactConnectedIn_self {S : Set F} {a : F} (ha : a ∈ S) :
    CompactConnectedIn S a a :=
  ⟨{a}, isCompact_singleton, isPreconnected_singleton, singleton_subset_iff.mpr ha,
    mem_singleton a, mem_singleton a⟩

private theorem compactConnectedIn_of_core_component {embed : F → X}
    (e : Topology.IsOpenEmbedding embed) {S : Set F} {C : Set X}
    (hC : IsCompact C) (hRange : C ⊆ range embed)
    (hFinite : ∀ y : F, embed y ∈ C → y ∈ S)
    {x y : C} (hxy : y ∈ connectedComponent x) {p q : F}
    (hp : embed p = x.val) (hq : embed q = y.val) : CompactConnectedIn S p q := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let T : Set X := Subtype.val '' connectedComponent x
  have hTC : T ⊆ C := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  have hTComp : IsCompact T := isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hTConn : IsPreconnected T :=
    isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hImage : embed '' (embed ⁻¹' T) = T := image_preimage_eq_of_subset (hTC.trans hRange)
  refine ⟨embed ⁻¹' T, e.isInducing.isCompact_iff.mpr (hImage.symm ▸ hTComp),
    e.isInducing.isPreconnected_image.mp (hImage.symm ▸ hTConn),
    fun w hw => hFinite w (hTC hw), ?_, ?_⟩
  · exact ⟨x, mem_connectedComponent, hp.symm⟩
  · exact ⟨y, hxy, hq.symm⟩

variable [CompactSpace X] [T2Space X]

/-- A compact connected limit can be spliced through finitely many boundary
neighbourhoods into a compact connected subset of the finite set. Compact
components of the remaining finite core carry the connections inside the core. -/
theorem compactConnectedIn_of_connected_limit_boundary_cover
    {embed : F → X} (e : Topology.IsOpenEmbedding embed)
    {S : Set F} {K : Set X} {a b : F} (hKComp : IsCompact K) (hK : IsPreconnected K)
    (haK : embed a ∈ K) (hbK : embed b ∈ K)
    (hFinite : ∀ y : F, embed y ∈ K → y ∈ S) (hApprox : K ⊆ closure (embed '' S))
    (boundaryPatch : ∀ x ∈ K, x ∉ range embed → ∃ O : Set X,
      IsOpen O ∧ x ∈ O ∧ ∀ y ∈ S, ∀ z ∈ S,
        embed y ∈ O → embed z ∈ O → CompactConnectedIn S y z) :
    CompactConnectedIn S a b := by
  classical
  let D : Set X := K \ range embed
  have hD : IsCompact D := hKComp.inter_right e.isOpen_range.isClosed_compl
  have hOuter (x : D) : ∃ O : Set X, IsOpen O ∧ x.val ∈ O ∧
      ∀ y ∈ S, ∀ z ∈ S, embed y ∈ O → embed z ∈ O → CompactConnectedIn S y z :=
    boundaryPatch x.val x.property.1 x.property.2
  choose O hO hMemO hPatch using hOuter
  have hInner (x : D) : ∃ V : Set X, IsOpen V ∧ x.val ∈ V ∧ closure V ⊆ O x := by
    obtain ⟨V, hV, hx, hVO⟩ :=
      normal_exists_closure_subset isClosed_singleton (hO x) (singleton_subset_iff.mpr (hMemO x))
    exact ⟨V, hV, hx (mem_singleton x.val), hVO⟩
  choose V hV hMemV hVO using hInner
  obtain ⟨s, hs⟩ := hD.elim_finite_subcover V hV (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hMemV ⟨x, hx⟩⟩)
  let C : Set X := K \ ⋃ i ∈ s, V i
  have hCComp : IsCompact C := hKComp.inter_right (isOpen_biUnion fun i _ => hV i).isClosed_compl
  have hCRange : C ⊆ range embed := by
    intro x hx
    by_contra h
    exact hx.2 (hs ⟨hx.1, h⟩)
  let label : Sum Bool ↥s → Set X
    | .inl false => {embed a}
    | .inl true => {embed b}
    | .inr i => K ∩ closure (V i.val)
  have hLabel (l : Sum Bool ↥s) : IsCompact (label l) := by
    rcases l with (_ | _) | i
    · exact isCompact_singleton
    · exact isCompact_singleton
    · exact hKComp.inter_right isClosed_closure
  have hLabelK (l : Sum Bool ↥s) : label l ⊆ K := by
    rcases l with (_ | _) | i
    · exact singleton_subset_iff.mpr haK
    · exact singleton_subset_iff.mpr hbK
    · exact inter_subset_left
  have hCover : K ⊆ C ∪ ⋃ l, label l := by
    intro x hx
    by_cases hCore : x ∈ C
    · exact Or.inl hCore
    · have hSmall : x ∈ ⋃ i ∈ s, V i := by
        by_contra h
        exact hCore ⟨hx, h⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hSmall
      exact Or.inr (mem_iUnion.mpr ⟨Sum.inr ⟨i, hi⟩, hx, subset_closure hxi⟩)
  have hNear (x : X) (hx : x ∈ K) (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) :
      ∃ y ∈ S, embed y ∈ U := by
    obtain ⟨_, hyU, ⟨y, hy, rfl⟩⟩ := mem_closure_iff.mp (hApprox hx) U hU hxU
    exact ⟨y, hy, hyU⟩
  have hRepresent (i : ↥s) : ∃ y ∈ S, embed y ∈ O i.val :=
    hNear i.val.val i.val.property.1 (O i.val) (hO i.val) (hMemO i.val)
  choose w hw hwO using hRepresent
  let rep : Sum Bool ↥s → F
    | .inl false => a
    | .inl true => b
    | .inr i => w i
  have hRep (l : Sum Bool ↥s) : rep l ∈ S := by
    rcases l with (_ | _) | i
    · exact hFinite a haK
    · exact hFinite b hbK
    · exact hw i
  have attachOuter (i : ↥s) {y : F} (hy : y ∈ S) (hyO : embed y ∈ O i.val) :
      CompactConnectedIn S (rep (Sum.inr i)) y :=
    hPatch i.val (w i) (hw i) y hy (hwO i) hyO
  have attach (l : Sum Bool ↥s) {y : F} (hy : y ∈ S) (hyL : embed y ∈ label l) :
      CompactConnectedIn S (rep l) y := by
    rcases l with (_ | _) | i
    · have h : y = a := e.isEmbedding.injective (mem_singleton_iff.mp hyL)
      subst y
      exact compactConnectedIn_self hy
    · have h : y = b := e.isEmbedding.injective (mem_singleton_iff.mp hyL)
      subst y
      exact compactConnectedIn_self hy
    · exact attachOuter i hy (hVO i.val (show embed y ∈ K ∩ closure (V i.val) from hyL).2)
  have hBoundaryLabel {x : X} (hx : x ∉ range embed) {l : Sum Bool ↥s}
      (hxL : x ∈ label l) : ∃ i : ↥s, l = Sum.inr i ∧ x ∈ O i.val := by
    rcases l with (_ | _) | i
    · have h : x = embed a := mem_singleton_iff.mp hxL
      exact (hx ⟨a, h.symm⟩).elim
    · have h : x = embed b := mem_singleton_iff.mp hxL
      exact (hx ⟨b, h.symm⟩).elim
    · exact ⟨i, rfl, hVO i.val (show x ∈ K ∩ closure (V i.val) from hxL).2⟩
  have hEdge {l r : Sum Bool ↥s} (h : CompactCoverAdjacent C label l r) :
      CompactConnectedIn S (rep l) (rep r) := by
    rcases h with ⟨x, hxL, hxR⟩ | ⟨x, y, hxL, hyR, hComp⟩
    · by_cases hRange : x ∈ range embed
      · obtain ⟨z, rfl⟩ := hRange
        have hz := hFinite z (hLabelK l hxL)
        exact (attach l hz hxL).trans (attach r hz hxR).symm
      · have hxK := hLabelK l hxL
        obtain ⟨i, rfl, hxi⟩ := hBoundaryLabel hRange hxL
        obtain ⟨j, rfl, hxj⟩ := hBoundaryLabel hRange hxR
        obtain ⟨z, hz, hzi, hzj⟩ :=
          hNear x hxK (O i.val ∩ O j.val) ((hO i.val).inter (hO j.val)) ⟨hxi, hxj⟩
        exact (attachOuter i hz hzi).trans (attachOuter j hz hzj).symm
    · obtain ⟨p, hp⟩ := hCRange x.property
      obtain ⟨q, hq⟩ := hCRange y.property
      have hpS := hFinite p (hp.symm ▸ x.property.1)
      have hqS := hFinite q (hq.symm ▸ y.property.1)
      have hpq := compactConnectedIn_of_core_component e hCComp hCRange
        (fun z hz => hFinite z hz.1) hComp hp hq
      exact ((attach l hpS (hp.symm ▸ hxL)).trans hpq).trans
        (attach r hqS (hq.symm ▸ hyR)).symm
  have hRoute := reflTransGen_compactCoverAdjacent hK hCComp label hLabel hLabelK hCover
    (i := Sum.inl false) (j := Sum.inl true)
    ⟨embed a, mem_singleton _⟩ ⟨embed b, mem_singleton _⟩
  have hRouteConnect {l : Sum Bool ↥s}
      (h : Relation.ReflTransGen (CompactCoverAdjacent C label) (Sum.inl false) l) :
      CompactConnectedIn S (rep (Sum.inl false)) (rep l) := by
    induction h with
    | refl => exact compactConnectedIn_self (hRep (Sum.inl false))
    | tail _ hedge ih => exact ih.trans (hEdge hedge)
  exact hRouteConnect hRoute

open private exists_connected_critical_compactification_limit
  from Isomerization.BoundedApproximateMinimax in
/-- Boundary approximation and exact boundary splices alone produce a compact
connected witness at the critical finite level. -/
theorem compactConnectedIn_of_boundary_neighbourhoods_without_local_connectedness
    {embed : F → X} (e : Topology.IsOpenEmbedding embed) {energy : F → ℝ} {a b : F}
    (he : Continuous energy) (initial : Nonempty (Path a b))
    (boundaryApprox : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → x ∈ closure (embed '' {y | energy y ≤ mountainPass energy a b}))
    (boundaryPatch : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ∀ y ∈ O ∩ (embed '' {r | energy r ≤ mountainPass energy a b}),
          ∀ z ∈ O ∩ (embed '' {r | energy r ≤ mountainPass energy a b}),
            JoinedIn (embed '' {r | energy r ≤ mountainPass energy a b}) y z) :
    CompactConnectedIn {x | energy x ≤ mountainPass energy a b} a b := by
  obtain ⟨K, hKComp, hKConn, haK, hbK, hK⟩ :=
    exists_connected_critical_compactification_limit he e.continuous initial
  let S := {x | energy x ≤ mountainPass energy a b}
  have hFinite (x : F) (hx : embed x ∈ K) : x ∈ S := finite_mem_compactifiedSublevel e he (hK hx)
  have hApprox : K ⊆ closure (embed '' S) := by
    intro x hx
    by_cases hRange : x ∈ range embed
    · obtain ⟨y, rfl⟩ := hRange
      exact subset_closure (mem_image_of_mem embed (hFinite y hx))
    · exact boundaryApprox x (hK hx) hRange
  refine compactConnectedIn_of_connected_limit_boundary_cover e hKComp hKConn haK hbK
    hFinite hApprox ?_
  intro x hx hRange
  obtain ⟨O, hO, hxO, hJoin⟩ := boundaryPatch x (hK hx) hRange
  refine ⟨O, hO, hxO, fun y hy z hz hyO hzO => ?_⟩
  exact compactConnectedIn_of_joinedIn ((e.isInducing.joinedIn_image hy hz).mp
    (hJoin (embed y) ⟨hyO, mem_image_of_mem embed hy⟩
      (embed z) ⟨hzO, mem_image_of_mem embed hz⟩))

end Isomerization
