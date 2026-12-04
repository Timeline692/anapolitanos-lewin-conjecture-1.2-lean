import Isomerization.Conjecture
import Mathlib.Topology.Algebra.Module.LocallyConvex

open Set Filter
open scoped unitInterval

noncomputable section
namespace Isomerization

section ApproximatePaths

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- Uniformly bounded connections at every positive energy tolerance give a
bounded minimizing sequence for the mountain pass. -/
theorem bounded_minmax_sequence_of_uniform_approximate_connections
    {energy size : X → ℝ} (he : Continuous energy) {R : ℝ}
    (hJoin : ∀ ε : ℝ, 0 < ε →
      JoinedIn {x | energy x ≤ mountainPass energy a b + ε ∧ size x ≤ R} a b) :
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight energy (paths n)) atTop (nhds (mountainPass energy a b)) ∧
      ∀ n t, size (paths n t) ≤ R := by
  let ε (n : ℕ) := 1 / (n + 1 : ℝ)
  let j (n : ℕ) := hJoin (ε n) (by dsimp [ε]; positivity)
  let p (n : ℕ) := (j n).somePath
  have hLower (n : ℕ) : mountainPass energy a b ≤ pathHeight energy (p n) := by
    apply csInf_le
    · exact ⟨energy a, by rintro _ ⟨q, rfl⟩; exact pathHeight_ge_start he q⟩
    · exact ⟨p n, rfl⟩
  have hUpper (n : ℕ) : pathHeight energy (p n) ≤ mountainPass energy a b + ε n := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact ((j n).somePath_mem t).1
  have hTend : Tendsto (fun n => mountainPass energy a b + ε n) atTop (nhds (mountainPass energy a b)) := by
    simpa only [ε, add_zero] using (tendsto_const_nhds (x := mountainPass energy a b)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨p, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend hLower hUpper,
    fun n t => ((j n).somePath_mem t).2⟩

private theorem joinedIn_open_of_preconnected_subset [LocPathConnectedSpace X]
    {K O : Set X} (hO : IsOpen O) (hK : IsPreconnected K) (hKO : K ⊆ O)
    (ha : a ∈ K) (hb : b ∈ K) : JoinedIn O a b := by
  have hMem : b ∈ connectedComponentIn O a := hK.subset_connectedComponentIn ha hKO hb
  rw [connectedComponentIn_eq_image (hKO ha)] at hMem
  obtain ⟨⟨b', hb'⟩, hComp, rfl⟩ := hMem
  letI : LocPathConnectedSpace O := hO.locPathConnectedSpace
  rw [← pathComponent_eq_connectedComponent] at hComp
  exact (joinedIn_iff_joined (hKO ha) hb').mpr hComp

/-- A compact preconnected finite subset of the critical closed sublevel
gives uniformly bounded minimizing paths at arbitrarily small excess energy.
Local path connectedness is needed only in the ambient finite space. -/
theorem bounded_minmax_sequence_of_compact_preconnected_sublevel [LocPathConnectedSpace X]
    {energy size : X → ℝ} (he : Continuous energy) (hs : Continuous size)
    {K : Set X} (hCompact : IsCompact K) (hConnected : IsPreconnected K)
    (ha : a ∈ K) (hb : b ∈ K) (hLevel : K ⊆ {x | energy x ≤ mountainPass energy a b}) :
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight energy (paths n)) atTop (nhds (mountainPass energy a b)) ∧
      ∃ R : ℝ, ∀ n t, size (paths n t) ≤ R := by
  obtain ⟨B, hB⟩ := (hCompact.image hs).bddAbove
  have hJoin (ε : ℝ) (hε : 0 < ε) :
      JoinedIn {x | energy x ≤ mountainPass energy a b + ε ∧ size x ≤ B + 1} a b := by
    let O := {x | energy x < mountainPass energy a b + ε} ∩ {x | size x < B + 1}
    have hO : IsOpen O := (isOpen_lt he continuous_const).inter (isOpen_lt hs continuous_const)
    have hKO : K ⊆ O := fun x hx =>
      ⟨(hLevel hx).trans_lt (lt_add_of_pos_right _ hε),
        (hB (mem_image_of_mem size hx)).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩
    exact (joinedIn_open_of_preconnected_subset hO hConnected hKO ha hb).mono
      (fun _ hx => ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨paths, htend, hbound⟩ := bounded_minmax_sequence_of_uniform_approximate_connections he hJoin
  exact ⟨paths, htend, B + 1, hbound⟩

end ApproximatePaths

private theorem isOpen_injective_nuclear_positions (m : Molecule) :
    IsOpen {Y : Positions m.nuclei | Function.Injective Y} := by
  have hEq : {Y : Positions m.nuclei | Function.Injective Y} =
      ⋂ i : Fin m.nuclei, ⋂ j : Fin m.nuclei, {Y | i = j ∨ Y i ≠ Y j} := by
    ext Y
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h i j
      exact or_iff_not_imp_right.mpr (fun hn => h (not_ne_iff.mp hn))
    · intro h i j heq
      exact (h i j).resolve_right (not_not_intro heq)
  rw [hEq]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : i = j
  · simpa only [h, true_or, setOf_true] using (isOpen_univ : IsOpen (univ : Set (Positions m.nuclei)))
  · simpa only [h, false_or] using (isOpen_ne_fun (continuous_apply i) (continuous_apply j) :
      IsOpen {Y : Positions m.nuclei | Y i ≠ Y j})

/-- The finite anchored collision-free space is locally path connected. It is
a continuous retract of the open, collision-free Euclidean configuration space. -/
theorem anchoredConfiguration_locPathConnectedSpace (m : Molecule) (i : Fin m.nuclei) :
    LocPathConnectedSpace (AnchoredConfiguration m i) := by
  letI : LocPathConnectedSpace (Configuration m) := (isOpen_injective_nuclear_positions m).locPathConnectedSpace
  have hSection : Function.LeftInverse (anchorConfiguration i)
      (Subtype.val : AnchoredConfiguration m i → Configuration m) := by
    intro Y
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change Y.val.val j + -Y.val.val i = Y.val.val j
    rw [Y.property, neg_zero, add_zero]
  exact (Topology.IsQuotientMap.of_inverse continuous_subtype_val
    (continuous_anchorConfiguration i) hSection).locPathConnectedSpace

/-- A compact connected set of finite anchored Coulomb configurations in
the critical sublevel suffices for the bounded minimizing sequence of the conjecture. -/
theorem coulomb_bounded_minmax_sequence_of_anchored_compact_preconnected
    (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m)
    {K : Set (AnchoredConfiguration m i)} (hCompact : IsCompact K) (hConnected : IsPreconnected K)
    (ha : anchorConfiguration i a ∈ K) (hb : anchorConfiguration i b ∈ K)
    (hLevel : K ⊆ {x | groundEnergy m x.val ≤ mountainPass (groundEnergy m) a b}) :
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight (groundEnergy m) (paths n))
        atTop (nhds (mountainPass (groundEnergy m) a b)) ∧
      ∃ R : ℝ, ∀ n t j, ‖(paths n t).val j‖ ≤ R := by
  letI := anchoredConfiguration_locPathConnectedSpace m i
  let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
  let size (q : AnchoredConfiguration m i) := ‖q.val.val‖
  have he : Continuous energy := (groundEnergy_continuous m).comp continuous_subtype_val
  have hs : Continuous size := continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hCrit : K ⊆ {x | energy x ≤ mountainPass energy (anchorConfiguration i a) (anchorConfiguration i b)} := by
    simpa only [energy, mountainPass_anchorConfiguration] using hLevel
  obtain ⟨p, htend, R, hbound⟩ :=
    bounded_minmax_sequence_of_compact_preconnected_sublevel he hs hCompact hConnected ha hb hCrit
  exact restore_bounded_minmax_sequence p htend
    (R := R) (fun n t j => (norm_le_pi_norm (p n t).val.val j).trans (hbound n t))

section CompactConnections

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]

/-- Two points are joined by a compact connected subset of the indicated
finite set. The two endpoint memberships supply nonemptiness. -/
def CompactConnectedIn (S : Set F) (a b : F) : Prop :=
  ∃ K : Set F, IsCompact K ∧ IsPreconnected K ∧ K ⊆ S ∧ a ∈ K ∧ b ∈ K

theorem compactConnectedIn_of_joinedIn {S : Set F} {a b : F} (h : JoinedIn S a b) :
    CompactConnectedIn S a b := by
  refine ⟨range h.somePath, isCompact_range h.somePath.continuous,
    isPreconnected_range h.somePath.continuous, range_subset_iff.mpr h.somePath_mem, ?_, ?_⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

theorem CompactConnectedIn.symm {S : Set F} {a b : F} (h : CompactConnectedIn S a b) :
    CompactConnectedIn S b a := by
  obtain ⟨K, hCompact, hConnected, hS, ha, hb⟩ := h
  exact ⟨K, hCompact, hConnected, hS, hb, ha⟩

theorem CompactConnectedIn.trans {S : Set F} {a b c : F}
    (hab : CompactConnectedIn S a b) (hbc : CompactConnectedIn S b c) :
    CompactConnectedIn S a c := by
  obtain ⟨K, hK, hKC, hKS, ha, hb⟩ := hab
  obtain ⟨L, hL, hLC, hLS, hb', hc⟩ := hbc
  exact ⟨K ∪ L, hK.union hL, IsPreconnected.union b hb hb' hKC hLC,
    union_subset hKS hLS, Or.inl ha, Or.inr hc⟩

/-- The component-label argument also works with compact connected finite
witnesses. A common finite point in an overlap joins their compact unions. -/
theorem compactConnectedIn_of_connected_limit {embed : F → X} {S : Set F} {K : Set X} {a b : F}
    (hConnected : IsPreconnected K) (hApprox : K ⊆ closure (embed '' S))
    (hPatch : ∀ x ∈ K, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ S, ∀ z ∈ S, embed y ∈ O → embed z ∈ O → CompactConnectedIn S y z)
    (haK : embed a ∈ K) (hbK : embed b ∈ K) (haS : a ∈ S) (hbS : b ∈ S) :
    CompactConnectedIn S a b := by
  classical
  have hOpen (x : K) : ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
      ∀ y ∈ S, ∀ z ∈ S, embed y ∈ O → embed z ∈ O → CompactConnectedIn S y z :=
    hPatch x x.property
  choose O hO hxO hConnect using hOpen
  have hRep (x : K) : ∃ y ∈ S, embed y ∈ O x := by
    obtain ⟨_, hO', ⟨y, hy, rfl⟩⟩ := mem_closure_iff.mp (hApprox x.property) (O x) (hO x) (hxO x)
    exact ⟨y, hy, hO'⟩
  choose w hw hwO using hRep
  let label (x : K) : Set F := {y | CompactConnectedIn S (w x) y}
  have hLabel : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_exists_open label).mpr
    intro x
    refine ⟨Subtype.val ⁻¹' O x, (hO x).preimage continuous_subtype_val, hxO x, ?_⟩
    intro y hy
    obtain ⟨_, hzO, ⟨z, hz, rfl⟩⟩ := mem_closure_iff.mp (hApprox y.property) (O x ∩ O y)
      ((hO x).inter (hO y)) ⟨hy, hxO y⟩
    have hxy : CompactConnectedIn S (w x) (w y) :=
      (hConnect x (w x) (hw x) z hz (hwO x) hzO.1).trans
        (hConnect y (w y) (hw y) z hz (hwO y) hzO.2).symm
    ext v
    exact ⟨hxy.trans, hxy.symm.trans⟩
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hConnected
  let aa : K := ⟨embed a, haK⟩
  let bb : K := ⟨embed b, hbK⟩
  have hSame := hLabel.apply_eq_of_preconnectedSpace aa bb
  have ha := hConnect aa (w aa) (hw aa) a haS (hwO aa) (hxO aa)
  have hb : b ∈ label bb := hConnect bb (w bb) (hw bb) b hbS (hwO bb) (hxO bb)
  have hb' : b ∈ label aa := hSame.symm ▸ hb
  exact ha.symm.trans hb'

variable [CompactSpace X] [T2Space X]

private theorem exists_connected_critical_compactification_limit {embed : F → X}
    {energy : F → ℝ} {a b : F} (he : Continuous energy) (hEmbed : Continuous embed)
    (initial : Nonempty (Path a b)) :
    ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ embed a ∈ K ∧ embed b ∈ K ∧
      K ⊆ compactifiedSublevel embed energy (mountainPass energy a b) := by
  classical
  letI : Nonempty (Path a b) := initial
  let c := mountainPass energy a b
  let A (n : ℕ) : Set X := embed '' {x | energy x ≤ c + 1 / (n + 1 : ℝ)}
  have hAnti : Antitone A := by
    intro m n hmn
    apply image_mono
    intro x hx
    have hCast : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact hx.trans (add_le_add_left (one_div_le_one_div_of_le (by positivity) (by linarith only [hCast])) c)
  have hPaths (n : ℕ) : JoinedIn (A n) (embed a) (embed b) := by
    have hLow : BddBelow (range fun p : Path a b => pathHeight energy p) :=
      ⟨energy a, by rintro _ ⟨p, rfl⟩; exact pathHeight_ge_start he p⟩
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (csInf_lt_iff hLow (range_nonempty _)).mp
      (show c < c + 1 / (n + 1 : ℝ) from lt_add_of_pos_right _ (by positivity))
    refine ⟨p.map hEmbed, fun t => ⟨p t, ?_, rfl⟩⟩
    exact (le_csSup (isCompact_range (he.comp p.continuous)).bddAbove ⟨t, rfl⟩).trans hp.le
  obtain ⟨K, hCompact, hPreconnected, haK, hbK, hK⟩ := exists_connected_path_limit hAnti hPaths
  exact ⟨K, hCompact, hPreconnected, haK, hbK, fun x hx => mem_iInter.mpr (fun n => hK n hx)⟩

/-- The compactification argument produces a finite compact connected
critical witness when finite and boundary patches admit compact connected
splices. No local path connectedness of the critical sublevel is assumed. -/
theorem compactConnectedIn_of_compactification_patches {embed : F → X}
    (e : Topology.IsOpenEmbedding embed) {energy : F → ℝ} {a b : F}
    (he : Continuous energy) (initial : Nonempty (Path a b))
    (boundaryApprox : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → x ∈ closure (embed '' {y | energy y ≤ mountainPass energy a b}))
    (patch : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b), ∃ O : Set X,
      IsOpen O ∧ x ∈ O ∧ ∀ y z : F, energy y ≤ mountainPass energy a b →
        energy z ≤ mountainPass energy a b → embed y ∈ O → embed z ∈ O →
          CompactConnectedIn {w | energy w ≤ mountainPass energy a b} y z) :
    CompactConnectedIn {x | energy x ≤ mountainPass energy a b} a b := by
  obtain ⟨K, _, hConnected, haK, hbK, hK⟩ :=
    exists_connected_critical_compactification_limit he e.continuous initial
  let S := {x | energy x ≤ mountainPass energy a b}
  have hFinite (x : F) (hx : embed x ∈ K) : x ∈ S := finite_mem_compactifiedSublevel e he (hK hx)
  have hApprox : K ⊆ closure (embed '' S) := by
    intro x hx
    by_cases hn : x ∈ range embed
    · obtain ⟨y, rfl⟩ := hn
      exact subset_closure (mem_image_of_mem embed (hFinite y hx))
    · exact boundaryApprox x (hK hx) hn
  refine compactConnectedIn_of_connected_limit hConnected hApprox ?_ haK hbK (hFinite a haK) (hFinite b hbK)
  intro x hx
  obtain ⟨O, hO, hxO, hOjoin⟩ := patch x (hK hx)
  exact ⟨O, hO, hxO, fun y hy z hz => hOjoin y z hy hz⟩

/-- On a locally connected closed subset of a locally compact Hausdorff
space, a finite point has an open neighbourhood whose sublevel points
lie in one compact connected subset of the sublevel. -/
theorem finite_compactConnected_neighbourhood {embed : F → X} (e : Topology.IsOpenEmbedding embed)
    {S : Set F} (hClosed : IsClosed S) [LocallyConnectedSpace S] {x : F} (hx : x ∈ S) :
    ∃ O : Set X, IsOpen O ∧ embed x ∈ O ∧
      ∀ y ∈ S, ∀ z ∈ S, embed y ∈ O → embed z ∈ O → CompactConnectedIn S y z := by
  letI : T2Space F := e.isEmbedding.t2Space
  letI : LocallyCompactSpace F := e.locallyCompactSpace
  letI : LocallyCompactSpace S := hClosed.locallyCompactSpace
  let xS : S := ⟨x, hx⟩
  obtain ⟨L, hL, hxL, _⟩ := exists_compact_subset (isOpen_univ : IsOpen (univ : Set S)) (mem_univ xS)
  obtain ⟨V, ⟨hV, hxV, hVC⟩, hVL⟩ := (LocallyConnectedSpace.open_connected_basis xS).mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hxL)
  have hClosure : IsCompact (closure V) :=
    hL.of_isClosed_subset isClosed_closure (closure_minimal hVL hL.isClosed)
  obtain ⟨O, hO, hVO⟩ := (isOpen_induced_iff (f := (Subtype.val : S → F))).mp hV
  have hxO : x ∈ O := by rw [← hVO] at hxV; exact hxV
  refine ⟨embed '' O, e.isOpenMap _ hO, mem_image_of_mem embed hxO, ?_⟩
  rintro y hy z hz ⟨y', hyO, hyEq⟩ ⟨z', hzO, hzEq⟩
  have hyV : (⟨y, hy⟩ : S) ∈ V := by
    rw [← hVO]
    exact e.isEmbedding.injective hyEq ▸ hyO
  have hzV : (⟨z, hz⟩ : S) ∈ V := by
    rw [← hVO]
    exact e.isEmbedding.injective hzEq ▸ hzO
  refine ⟨Subtype.val '' closure V, hClosure.image continuous_subtype_val,
    hVC.isPreconnected.closure.image _ continuous_subtype_val.continuousOn, ?_,
    ⟨⟨y, hy⟩, subset_closure hyV, rfl⟩, ⟨⟨z, hz⟩, subset_closure hzV, rfl⟩⟩
  rintro _ ⟨p, _, rfl⟩
  exact p.property

/-- Local connectedness of the finite critical sublevel can replace its
local path connectedness. The same exact boundary joins provide compact
connected finite witnesses through their path images. -/
theorem compactConnectedIn_of_boundary_neighbourhoods {embed : F → X}
    (e : Topology.IsOpenEmbedding embed) {energy : F → ℝ} {a b : F}
    (he : Continuous energy) (initial : Nonempty (Path a b))
    [LocallyConnectedSpace {x : F | energy x ≤ mountainPass energy a b}]
    (boundaryApprox : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → x ∈ closure (embed '' {y | energy y ≤ mountainPass energy a b}))
    (boundaryPatch : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
        ∀ y ∈ O ∩ (embed '' {r | energy r ≤ mountainPass energy a b}),
          ∀ z ∈ O ∩ (embed '' {r | energy r ≤ mountainPass energy a b}),
            JoinedIn (embed '' {r | energy r ≤ mountainPass energy a b}) y z) :
    CompactConnectedIn {x | energy x ≤ mountainPass energy a b} a b := by
  let S := {x | energy x ≤ mountainPass energy a b}
  apply compactConnectedIn_of_compactification_patches e he initial boundaryApprox
  intro x hx
  by_cases hFin : x ∈ range embed
  · obtain ⟨r, rfl⟩ := hFin
    have hr : r ∈ S := finite_mem_compactifiedSublevel e he hx
    obtain ⟨O, hO, hxO, hOjoin⟩ := finite_compactConnected_neighbourhood e (isClosed_le he continuous_const) hr
    exact ⟨O, hO, hxO, fun y z hy hz => hOjoin y hy z hz⟩
  · obtain ⟨O, hO, hxO, hOjoin⟩ := boundaryPatch x hx hFin
    refine ⟨O, hO, hxO, fun y z hy hz hyO hzO => ?_⟩
    have h := hOjoin (embed y) ⟨hyO, mem_image_of_mem embed (show y ∈ S from hy)⟩
      (embed z) ⟨hzO, mem_image_of_mem embed (show z ∈ S from hz)⟩
    exact compactConnectedIn_of_joinedIn ((e.isInducing.joinedIn_image hy hz).mp h)

end CompactConnections

end Isomerization
