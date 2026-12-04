import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Order.Compact

open Set Filter Topology

noncomputable section
namespace Isomerization

private theorem isOpen_sdiff_negativePathComponent {X : Type*} [TopologicalSpace X]
    [LocPathConnectedSpace X] {S : Set X} (hS : IsOpen S) (a : X) :
    IsOpen (S \ pathComponentIn S a) := by
  rw [isOpen_iff_mem_nhds]
  intro b hb
  refine mem_of_superset ((hS.pathComponentIn b).mem_nhds (mem_pathComponentIn_self hb.1)) ?_
  intro z hz
  have hBZ : JoinedIn S b z := hz
  exact ⟨hBZ.mem.2, fun ha => hb.2 ((show JoinedIn S a z from ha).trans hBZ.symm)⟩

/-- Compactness of the fibre and continuity of the objective make the
attained minimum value continuous in the base parameter. -/
theorem continuous_compactFibreMinimum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {F : X × Y → ℝ} (hF : Continuous F)
    {m : X → ℝ} (hAttain : ∀ x, ∃ y, F (x, y) = m x) (hLower : ∀ x y, m x ≤ F (x, y)) :
    Continuous m := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    let K : Set (X × Y) := {p | F p ≤ a}
    have hK : IsClosed K := isClosed_le hF continuous_const
    have hClosed : IsClosed (Prod.fst '' K) := isClosedMap_fst_of_compactSpace _ hK
    have hEq : {z | a < m z} = (Prod.fst '' K)ᶜ := by
      ext z
      constructor
      · rintro hz ⟨⟨w, y⟩, hy, rfl⟩
        exact (not_lt_of_ge ((hLower w y).trans hy)) hz
      · intro hz
        by_contra hza
        obtain ⟨y, hy⟩ := hAttain z
        exact hz ⟨(z, y), hy.trans_le (le_of_not_gt hza), rfl⟩
    exact (hEq.symm ▸ hClosed.isOpen_compl : IsOpen {z | a < m z}).mem_nhds ha
  · intro a ha
    let O : Set (X × Y) := {p | F p < a}
    have hOpen : IsOpen (Prod.fst '' O) := isOpenMap_fst _ (isOpen_lt hF continuous_const)
    have hEq : {z | m z < a} = Prod.fst '' O := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy⟩ := hAttain z
        exact ⟨(z, y), hy.trans_lt hz, rfl⟩
      · rintro ⟨⟨w, y⟩, hy, rfl⟩
        exact (hLower w y).trans_lt hy
    exact (hEq.symm ▸ hOpen : IsOpen {z | m z < a}).mem_nhds ha

/-- Each strict negative path component of a continuous function on a compact,
locally path-connected space contains a local minimum. -/
theorem negativeFibre_has_joined_minimum {Y : Type*} [TopologicalSpace Y]
    [LocPathConnectedSpace Y] [CompactSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {y : Y} (hy : f y < 0) :
    ∃ w, JoinedIn {z | f z < 0} y w ∧ IsLocalMin f w := by
  let S : Set Y := {z | f z < 0}
  let C := pathComponentIn S y
  have hS : IsOpen S := isOpen_lt hf continuous_const
  have hyC : y ∈ C := mem_pathComponentIn_self hy
  obtain ⟨w, hw, hMin⟩ := isClosed_closure.isCompact.exists_isMinOn
    (show (closure C).Nonempty from ⟨y, subset_closure hyC⟩) hf.continuousOn
  have hwNeg : w ∈ S := (hMin (subset_closure hyC)).trans_lt hy
  have hwC : w ∈ C := by
    by_contra hn
    obtain ⟨z, hz₁, hz₂⟩ := (mem_closure_iff.mp hw) (S \ C)
      (isOpen_sdiff_negativePathComponent hS y) ⟨hwNeg, hn⟩
    exact hz₁.2 hz₂
  have hLocal : IsLocalMin f w := hMin.isLocalMin
    (mem_of_superset ((hS.pathComponentIn y).mem_nhds hwC) subset_closure)
  exact ⟨w, hwC, hLocal⟩

private theorem joinedIn_negativeRegion_of_fibre_path {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {F : X × Y → ℝ} {x : X} {u v : Y}
    (h : JoinedIn {y | F (x, y) < 0} u v) : JoinedIn {p | F p < 0} (x, u) (x, v) := by
  have hCont : Continuous (fun y : Y => (x, y)) := continuous_const.prodMk continuous_id
  refine (h.map hCont).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy

/-- For this criterion each fibre has a negative value and every local
minimum is global. Under those hypotheses every negative path component
projects onto the whole connected base, so a single path-connected negative
fibre connects the entire negative region. -/
theorem isPathConnected_negativeRegion_of_fibre_minima {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace X] [CompactSpace Y]
    [LocPathConnectedSpace Y] [LocPathConnectedSpace (X × Y)]
    {F : X × Y → ℝ} (hF : Continuous F) (hNegative : ∀ x, ∃ y, F (x, y) < 0)
    (hLocalGlobal : ∀ x y, IsLocalMin (fun z => F (x, z)) y → ∀ z, F (x, y) ≤ F (x, z))
    (x₀ : X) (hFibre₀ : IsPathConnected {y | F (x₀, y) < 0}) :
    IsPathConnected {p : X × Y | F p < 0} := by
  classical
  let S : Set (X × Y) := {p | F p < 0}
  have hS : IsOpen S := isOpen_lt hF continuous_const
  obtain ⟨y₀, hy₀⟩ := hNegative x₀
  have hExist (x : X) : ∃ y, ∀ z, F (x, y) ≤ F (x, z) := by
    have hSlice : Continuous (fun y : Y => F (x, y)) := hF.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, hy, hmin⟩ := isCompact_univ.exists_isMinOn ⟨y₀, mem_univ _⟩ hSlice.continuousOn
    exact ⟨y, fun z => hmin (mem_univ z)⟩
  choose minimizer hMin using hExist
  let m (x : X) := F (x, minimizer x)
  have hm : Continuous m := continuous_compactFibreMinimum hF (fun x => ⟨minimizer x, rfl⟩) hMin
  have hmNeg (x : X) : m x < 0 := by
    obtain ⟨y, hy⟩ := hNegative x
    exact (hMin x y).trans_lt hy
  let M : Set (X × Y) := {p | F p = m p.1}
  have hMClosed : IsClosed M := isClosed_eq hF (hm.comp continuous_fst)
  have hMS : M ⊆ S := fun p hp => (show F p = m p.1 from hp).trans_lt (hmNeg p.1)
  have hProjects (q : X × Y) (hq : q ∈ S) : Prod.fst '' pathComponentIn S q = univ := by
    let C := pathComponentIn S q
    have hCOpen : IsOpen C := hS.pathComponentIn q
    have hEq : Prod.fst '' C = Prod.fst '' (M ∩ C) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨x, y⟩, hyC, rfl⟩
        have hyS : (x, y) ∈ S := pathComponentIn_subset hyC
        have hSlice : Continuous (fun z => F (x, z)) := hF.comp (continuous_const.prodMk continuous_id)
        obtain ⟨w, hJoin, hw⟩ := negativeFibre_has_joined_minimum hSlice hyS
        have hwM : (x, w) ∈ M := le_antisymm (hLocalGlobal x w hw (minimizer x)) (hMin x w)
        have hFull : JoinedIn S (x, y) (x, w) := joinedIn_negativeRegion_of_fibre_path hJoin
        exact ⟨(x, w), ⟨hwM, (show JoinedIn S q (x, y) from hyC).trans hFull⟩, rfl⟩
      · exact image_mono inter_subset_right
    have hMC : IsClosed (M ∩ C) := by
      have hSet : M ∩ C = M ∩ (S \ C)ᶜ := by
        ext p
        refine ⟨fun ⟨hp, hc⟩ => ⟨hp, fun hOther => hOther.2 hc⟩, ?_⟩
        rintro ⟨hp, hOther⟩
        refine ⟨hp, ?_⟩
        by_contra hc
        exact hOther ⟨hMS hp, hc⟩
      rw [hSet]
      exact hMClosed.inter (isOpen_sdiff_negativePathComponent hS q).isClosed_compl
    have hClosed : IsClosed (Prod.fst '' C) := hEq.symm ▸ isClosedMap_fst_of_compactSpace _ hMC
    exact (show IsClopen (Prod.fst '' C) from ⟨hClosed, isOpenMap_fst _ hCOpen⟩).eq_univ
      ⟨q.1, q, mem_pathComponentIn_self hq, rfl⟩
  refine isPathConnected_iff.mpr ⟨⟨(x₀, y₀), hy₀⟩, ?_⟩
  intro a ha b hb
  have hAt (q : X × Y) (hq : q ∈ S) : JoinedIn S q (x₀, y₀) := by
    have hx : x₀ ∈ Prod.fst '' pathComponentIn S q := by rw [hProjects q hq]; exact mem_univ _
    obtain ⟨⟨x, y⟩, hJoin, heq⟩ := hx
    change x = x₀ at heq
    subst x
    have hy : (x₀, y) ∈ S := pathComponentIn_subset hJoin
    have hFibre := hFibre₀.joinedIn y hy y₀ hy₀
    exact (show JoinedIn S q (x₀, y) from hJoin).trans (joinedIn_negativeRegion_of_fibre_path hFibre)
  exact (hAt a ha).trans (hAt b hb).symm

/-- Restrict the fibre criterion to an open preconnected base. This covers
the nonzero-Hessian base when the objective is zero off that base. -/
theorem isPathConnected_negativeRegion_of_fibre_minima_on_openBase {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [LocPathConnectedSpace Y] [LocPathConnectedSpace (X × Y)]
    {F : X × Y → ℝ} (hF : Continuous F) {U : Set X} (hOpen : IsOpen U) (hConn : IsPreconnected U)
    (hActive : ∀ p, F p < 0 → p.1 ∈ U)
    (hNegative : ∀ x ∈ U, ∃ y, F (x, y) < 0)
    (hLocalGlobal : ∀ x ∈ U, ∀ y, IsLocalMin (fun z => F (x, z)) y → ∀ z, F (x, y) ≤ F (x, z))
    (x₀ : U) (hFibre₀ : IsPathConnected {y | F (x₀.val, y) < 0}) :
    IsPathConnected {p : X × Y | F p < 0} := by
  let embed : U × Y → X × Y := Prod.map Subtype.val id
  have hEmbed : Topology.IsOpenEmbedding embed := hOpen.isOpenEmbedding_subtypeVal.prodMap
    (Topology.IsOpenEmbedding.id : Topology.IsOpenEmbedding (id : Y → Y))
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hConn
  letI : LocPathConnectedSpace (U × Y) := hEmbed.locPathConnectedSpace
  have hPath : IsPathConnected {p : U × Y | F (embed p) < 0} :=
    isPathConnected_negativeRegion_of_fibre_minima (hF.comp hEmbed.continuous)
      (fun x => hNegative x.val x.property) (fun x => hLocalGlobal x.val x.property) x₀ hFibre₀
  have hEq : embed '' {p : U × Y | F (embed p) < 0} = {p : X × Y | F p < 0} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨(⟨p.1, hActive p hp⟩, p.2), hp, rfl⟩
  exact hEq ▸ hPath.image hEmbed.continuous

end Isomerization
