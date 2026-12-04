import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Compact
import Isomerization.Displacements

open Set
open scoped unitInterval

namespace Isomerization

section ComponentLabels

variable {X : Type*} [TopologicalSpace X]

/-- Section 6, component-label argument. A connected limiting set may meet the
boundary of the finite sublevel. An overlap of two open patches is witnessed
by a point of the finite sublevel, which can be outside the limiting set. -/
theorem joinedIn_of_connected_limit {S K : Set X} {a b : X}
    (connected : IsPreconnected K) (approximate : K ⊆ closure S)
    (patch : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, JoinedIn S y z)
    (haK : a ∈ K) (hbK : b ∈ K) (haS : a ∈ S) (hbS : b ∈ S) :
    JoinedIn S a b := by
  classical
  have providePatch (x : K) : ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧
      ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, JoinedIn S y z :=
    patch x x.property
  choose U openU memU joinU using providePatch
  have provideRepresentative (x : K) : (U x ∩ S).Nonempty :=
    mem_closure_iff.mp (approximate x.property) (U x) (openU x) (memU x)
  choose w memw using provideRepresentative
  let label : K → Set X := fun x => pathComponentIn S (w x)
  have constant : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_exists_open label).mpr
    intro x
    refine ⟨Subtype.val ⁻¹' U x, (openU x).preimage continuous_subtype_val, memU x, ?_⟩
    intro y hy
    obtain ⟨z, hz⟩ := mem_closure_iff.mp (approximate y.property) (U x ∩ U y)
      ((openU x).inter (openU y)) ⟨hy, memU y⟩
    have hzx : JoinedIn S (w x) z := joinU x _ (memw x) _ ⟨hz.1.1, hz.2⟩
    have hzy : JoinedIn S (w y) z := joinU y _ (memw y) _ ⟨hz.1.2, hz.2⟩
    exact (pathComponentIn_congr hzy).symm.trans (pathComponentIn_congr hzx)
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp connected
  let aa : K := ⟨a, haK⟩
  let bb : K := ⟨b, hbK⟩
  have same := constant.apply_eq_of_preconnectedSpace aa bb
  have haw : JoinedIn S (w aa) a := joinU aa _ (memw aa) _ ⟨memU aa, haS⟩
  have hbw : JoinedIn S (w bb) b := joinU bb _ (memw bb) _ ⟨memU bb, hbS⟩
  have hb' : b ∈ pathComponentIn S (w aa) := by
    rw [show pathComponentIn S (w aa) = pathComponentIn S (w bb) from same]
    exact hbw
  exact haw.symm.trans hb'

end ComponentLabels

section CompactLimit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem preconnected_antitone_inter {A : ℕ → Set X} (anti : Antitone A)
    (closed : ∀ n, IsClosed (A n)) (joined : ∀ n, IsPreconnected (A n)) :
    IsPreconnected (⋂ n, A n) := by
  classical
  let K : Set X := ⋂ n, A n
  have hK : IsClosed K := isClosed_iInter closed
  intro u v hu hv cover uHit vHit
  by_contra dis
  have hleft : K ∩ u = K ∩ vᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxu⟩
      exact ⟨hx, fun hxv => dis ⟨x, hx, hxu, hxv⟩⟩
    · rintro ⟨hx, hnv⟩
      exact ⟨hx, (cover hx).resolve_right hnv⟩
  have hright : K ∩ v = K ∩ uᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxv⟩
      exact ⟨hx, fun hxu => dis ⟨x, hx, hxu, hxv⟩⟩
    · rintro ⟨hx, hnu⟩
      exact ⟨hx, (cover hx).resolve_left hnu⟩
  have hcLeft : IsClosed (K ∩ u) := by rw [hleft]; exact hK.inter hv.isClosed_compl
  have hcRight : IsClosed (K ∩ v) := by rw [hright]; exact hK.inter hu.isClosed_compl
  have hd : Disjoint (K ∩ u) (K ∩ v) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact dis ⟨x, hx.1, hx.2, hy.2⟩
  obtain ⟨U, V, hU, hV, uU, vV, hUV⟩ := normal_separation hcLeft hcRight hd
  have hcover : K ⊆ U ∪ V := by
    intro x hx
    rcases cover hx with hxu | hxv
    · exact Or.inl (uU ⟨hx, hxu⟩)
    · exact Or.inr (vV ⟨hx, hxv⟩)
  have directed : Directed (fun s t : Set X => s ⊇ t) A :=
    fun m n => ⟨max m n, anti (le_max_left m n), anti (le_max_right m n)⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact'
    directed (fun n => (closed n).isCompact) closed
    (fun x hx => (hU.union hV).mem_nhds (hcover hx))
  obtain ⟨xu, huK, hxu⟩ := uHit
  obtain ⟨xv, hvK, hxv⟩ := vHit
  obtain ⟨x, _, hxU, hxV⟩ := joined n U V hU hV hn
    ⟨xu, mem_iInter.mp huK n, uU ⟨huK, hxu⟩⟩
    ⟨xv, mem_iInter.mp hvK n, vV ⟨hvK, hxv⟩⟩
  exact (Set.disjoint_left.mp hUV hxU hxV)

/-- A decreasing intersection of closed path tails gives the connected limiting
set of Section 6. This argument uses compactness of the configuration
compactification directly and requires no choice of Hausdorff subsequence. -/
theorem exists_connected_path_limit {a b : X} {S : ℕ → Set X}
    (nested : Antitone S) (paths : ∀ n, JoinedIn (S n) a b) :
    ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ a ∈ K ∧ b ∈ K ∧
      ∀ n, K ⊆ closure (S n) := by
  let A : ℕ → Set X := fun n => closure (⋃ k : {k : ℕ // n ≤ k}, range (paths k).somePath)
  have closed (n : ℕ) : IsClosed (A n) := isClosed_closure
  have anti : Antitone A := by
    intro m n hmn
    apply closure_mono
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨k, hmn.trans k.property⟩, hk⟩
  have joined (n : ℕ) : IsPreconnected (A n) := by
    apply IsPreconnected.closure
    apply isPreconnected_iUnion
    · refine ⟨a, mem_iInter.mpr fun k => ?_⟩
      exact ⟨0, by simp⟩
    · intro k
      exact isPreconnected_range (paths k).somePath.continuous
  refine ⟨⋂ n, A n, (isClosed_iInter closed).isCompact,
    preconnected_antitone_inter anti closed joined, ?_, ?_, ?_⟩
  · exact mem_iInter.mpr fun n => subset_closure (mem_iUnion.mpr ⟨⟨n, le_rfl⟩, ⟨0, by simp⟩⟩)
  · exact mem_iInter.mpr fun n => subset_closure (mem_iUnion.mpr ⟨⟨n, le_rfl⟩, ⟨1, by simp⟩⟩)
  · intro n x hx
    apply closure_mono _ (mem_iInter.mp hx n)
    intro y hy
    obtain ⟨k, t, rfl⟩ := mem_iUnion.mp hy
    exact nested k.property ((paths k).somePath_mem t)

end CompactLimit

section MinMax

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- The height of an individual path. For continuous energies this supremum is a maximum. -/
noncomputable def pathHeight (energy : X → ℝ) (p : Path a b) : ℝ :=
  sSup (range fun t => energy (p t))

/-- The infimum of heights over paths joining the specified endpoints. -/
noncomputable def mountainPass (energy : X → ℝ) (a b : X) : ℝ :=
  sInf (range fun p : Path a b => pathHeight energy p)

private theorem compact_pathEnergy {energy : X → ℝ} (he : Continuous energy)
    (p : Path a b) : IsCompact (range fun t => energy (p t)) :=
  isCompact_range (he.comp p.continuous)

theorem pathHeight_ge_start {energy : X → ℝ} (he : Continuous energy) (p : Path a b) :
    energy a ≤ pathHeight energy p := by
  unfold pathHeight
  apply le_csSup (compact_pathEnergy he p).bddAbove
  exact ⟨0, by simp⟩

/-- Once the endpoints join in the closed sublevel, the path must attain the min--max. -/
theorem attains_mountainPass {energy : X → ℝ} (he : Continuous energy)
    (join : JoinedIn {x | energy x ≤ mountainPass energy a b} a b) :
    ∃ p : Path a b, pathHeight energy p = mountainPass energy a b ∧
      ∃ t, energy (p t) = mountainPass energy a b := by
  let p := join.somePath
  have hle : pathHeight energy p ≤ mountainPass energy a b := by
    unfold pathHeight
    refine csSup_le ⟨energy (p 0), ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact join.somePath_mem t
  have hge : mountainPass energy a b ≤ pathHeight energy p := by
    unfold mountainPass
    apply csInf_le
    · exact ⟨energy a, by rintro _ ⟨q, rfl⟩; exact pathHeight_ge_start he q⟩
    · exact ⟨p, rfl⟩
  have heq := le_antisymm hle hge
  have hs : pathHeight energy p ∈ range (fun t => energy (p t)) :=
    (compact_pathEnergy he p).sSup_mem ⟨energy (p 0), ⟨0, rfl⟩⟩
  obtain ⟨t, ht⟩ := hs
  exact ⟨p, heq, t, ht.trans heq⟩

/-- Repeating a minimizing path gives (9)--(10) with respect to any continuous
size function, in particular the maximum norm of finitely many nuclei. -/
theorem bounded_minmax_sequence {energy size : X → ℝ} (he : Continuous energy)
    (hs : Continuous size)
    (join : JoinedIn {x | energy x ≤ mountainPass energy a b} a b) :
    ∃ paths : ℕ → Path a b,
      Filter.Tendsto (fun n => pathHeight energy (paths n))
        Filter.atTop (nhds (mountainPass energy a b)) ∧
      ∃ R : ℝ, ∀ n t, size (paths n t) ≤ R := by
  obtain ⟨p, hp, _⟩ := attains_mountainPass he join
  have hcompact : IsCompact (range fun t => size (p t)) :=
    isCompact_range (hs.comp p.continuous)
  obtain ⟨R, hR⟩ := hcompact.bddAbove
  refine ⟨fun _ => p, ?_, R, ?_⟩
  · simpa only [hp] using (tendsto_const_nhds : Filter.Tendsto
      (fun _ : ℕ => mountainPass energy a b) Filter.atTop (nhds (mountainPass energy a b)))
  · intro _ t
    exact hR ⟨t, rfl⟩

end MinMax

section Compactification

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {a b : F}

/-- Limits of configurations at all positive tolerances around an energy level,
in the topology induced by the chosen compactification. -/
def compactifiedSublevel (embed : F → X) (energy : F → ℝ) (c : ℝ) : Set X :=
  ⋂ n : ℕ, closure (embed '' {x | energy x ≤ c + 1 / (n + 1 : ℝ)})

omit [CompactSpace X] [T2Space X] in
/-- Finite points of the compactified sublevel belong to the actual closed sublevel. -/
theorem finite_mem_compactifiedSublevel {embed : F → X} (e : Topology.IsOpenEmbedding embed)
    {energy : F → ℝ} (he : Continuous energy) {c : ℝ} {x : F}
    (hx : embed x ∈ compactifiedSublevel embed energy c) : energy x ≤ c := by
  unfold compactifiedSublevel at hx
  by_contra notLe
  have h := lt_of_not_ge notLe
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (energy x - c))
  have hpos : 0 < energy x - c := sub_pos.mpr h
  have hε : c + 1 / (n + 1 : ℝ) < energy x := by
    have hsmall : 1 / (n + 1 : ℝ) < energy x - c :=
      (div_lt_iff₀ (by positivity)).2
        (by nlinarith [(div_lt_iff₀ hpos).mp hn])
    linarith
  have hs : embed x ∈ closure (embed '' {y | energy y ≤ c + 1 / (n + 1 : ℝ)}) :=
    mem_iInter.mp hx n
  have hopen : IsOpen {y | c + 1 / (n + 1 : ℝ) < energy y} :=
    isOpen_lt continuous_const he
  obtain ⟨p, hpUpper, hpLower⟩ := mem_closure_iff.mp hs _
    (e.isOpenMap _ hopen) (mem_image_of_mem embed hε)
  obtain ⟨z, hz, hzEmbed⟩ := hpUpper
  obtain ⟨w, hw, hwEmbed⟩ := hpLower
  have same : z = w := e.isEmbedding.injective (hzEmbed.trans hwEmbed.symm)
  rw [same] at hz
  change c + 1 / (n + 1 : ℝ) < energy w at hz
  change energy w ≤ c + 1 / (n + 1 : ℝ) at hw
  exact (not_lt_of_ge hw) hz

/-- Compactification reduction for the min--max. The two boundary hypotheses are
the strict approximation and one-component neighbourhood established by the
fragment arguments of the manuscript. At finite points a relative component
neighbourhood suffices. -/
theorem attains_of_compactification {embed : F → X} (e : Topology.IsOpenEmbedding embed)
    {energy : F → ℝ} (he : Continuous energy) (initial : Nonempty (Path a b))
    (boundaryApprox : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → x ∈ closure (embed '' {y | energy y ≤ mountainPass energy a b}))
    (components : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (embed '' {y | energy y ≤ mountainPass energy a b}),
      ∀ z ∈ U ∩ (embed '' {y | energy y ≤ mountainPass energy a b}),
        JoinedIn (embed '' {y | energy y ≤ mountainPass energy a b}) y z) :
    JoinedIn {x | energy x ≤ mountainPass energy a b} a b := by
  classical
  letI : Nonempty (Path a b) := initial
  let c := mountainPass energy a b
  let S : Set F := {x | energy x ≤ c}
  let A (n : ℕ) : Set X := embed '' {x | energy x ≤ c + 1 / (n + 1 : ℝ)}
  have nested : Antitone A := by
    intro m n hmn
    apply image_mono
    intro x hx
    have cast_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have den_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := add_le_add_right cast_le 1
    exact le_trans hx (add_le_add_left (one_div_le_one_div_of_le (by positivity) den_le) c)
  have paths (n : ℕ) : JoinedIn (A n) (embed a) (embed b) := by
    have lb : BddBelow (range fun p : Path a b => pathHeight energy p) :=
      ⟨energy a, by rintro _ ⟨p, rfl⟩; exact pathHeight_ge_start he p⟩
    obtain ⟨bound, ⟨p, rfl⟩, hp⟩ := (csInf_lt_iff lb (range_nonempty _)).mp
      (show c < c + 1 / (n + 1 : ℝ) by
        exact lt_add_of_pos_right _ (by positivity))
    refine ⟨p.map e.continuous, ?_⟩
    intro t
    exact ⟨p t, le_trans (le_csSup (compact_pathEnergy he p).bddAbove ⟨t, rfl⟩) hp.le, rfl⟩
  obtain ⟨K, _, connected, haK, hbK, hK⟩ := exists_connected_path_limit nested paths
  have hK' : K ⊆ compactifiedSublevel embed energy c := by
    intro x hx
    unfold compactifiedSublevel
    exact mem_iInter.mpr fun n => hK n hx
  have finite x (hx : embed x ∈ K) : x ∈ S :=
    finite_mem_compactifiedSublevel e he (hK' hx)
  have approximate : K ⊆ closure (embed '' S) := by
    intro x hx
    by_cases hxFinite : x ∈ range embed
    · obtain ⟨y, rfl⟩ := hxFinite
      exact subset_closure (mem_image_of_mem embed (finite y hx))
    · exact boundaryApprox x (hK' hx) hxFinite
  have ha := finite a haK
  have hb := finite b hbK
  apply (e.isInducing.joinedIn_image ha hb).mp
  apply joinedIn_of_connected_limit connected approximate
    (fun x hx => components x (hK' hx)) haK hbK
  · exact mem_image_of_mem embed ha
  · exact mem_image_of_mem embed hb

omit [CompactSpace X] [T2Space X] in
/-- The finite part of the patch condition follows from local path connectedness
of the closed sublevel itself. -/
theorem finite_component_neighbourhood {embed : F → X} (e : Topology.IsOpenEmbedding embed)
    {S : Set F} [LocPathConnectedSpace S] {x : F} (hx : x ∈ S) :
    ∃ U : Set X, IsOpen U ∧ embed x ∈ U ∧
      ∀ y ∈ U ∩ (embed '' S), ∀ z ∈ U ∩ (embed '' S), JoinedIn (embed '' S) y z := by
  let xS : S := ⟨x, hx⟩
  obtain ⟨V, hV, hcomponent⟩ := (isOpen_induced_iff (f := (Subtype.val : S → F))).mp
    (IsOpen.pathComponent xS)
  have memComp (y : F) (hy : y ∈ S) (hyV : y ∈ V) :
      (⟨y, hy⟩ : S) ∈ pathComponent xS := by
    rw [← hcomponent]
    exact hyV
  have hxV : x ∈ V := by
    have hself := mem_pathComponent_self xS
    rw [← hcomponent] at hself
    exact hself
  refine ⟨embed '' V, e.isOpenMap _ hV, mem_image_of_mem embed hxV, ?_⟩
  rintro _ ⟨⟨y', hyV, hyEq⟩, y, hy, rfl⟩ _ ⟨⟨z', hzV, hzEq⟩, z, hz, rfl⟩
  have hyV' : y ∈ V := by rw [← e.isEmbedding.injective hyEq]; exact hyV
  have hzV' : z ∈ V := by rw [← e.isEmbedding.injective hzEq]; exact hzV
  have jy : Joined xS (⟨y, hy⟩ : S) := memComp y hy hyV'
  have jz : Joined xS (⟨z, hz⟩ : S) := memComp z hz hzV'
  exact (e.isInducing.joinedIn_image hy hz).mpr
    ((joinedIn_iff_joined hy hz).mpr (jy.symm.trans jz))

/-- Form of the final reduction using a local path-connectedness hypothesis on
the finite sublevel and open patches only for its boundary at infinity. -/
theorem joinedIn_of_boundary_neighbourhoods {embed : F → X}
    (e : Topology.IsOpenEmbedding embed) {energy : F → ℝ}
    (he : Continuous energy) (initial : Nonempty (Path a b))
    [LocPathConnectedSpace {x : F | energy x ≤ mountainPass energy a b}]
    (boundaryApprox : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → x ∈ closure (embed '' {y | energy y ≤ mountainPass energy a b}))
    (boundaryPatch : ∀ x ∈ compactifiedSublevel embed energy (mountainPass energy a b),
      x ∉ range embed → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U ∩ (embed '' {y | energy y ≤ mountainPass energy a b}),
        ∀ z ∈ U ∩ (embed '' {y | energy y ≤ mountainPass energy a b}),
          JoinedIn (embed '' {y | energy y ≤ mountainPass energy a b}) y z) :
    JoinedIn {x | energy x ≤ mountainPass energy a b} a b := by
  apply attains_of_compactification e he initial boundaryApprox
  intro x hx
  by_cases finite : x ∈ range embed
  · obtain ⟨y, rfl⟩ := finite
    exact finite_component_neighbourhood e (finite_mem_compactifiedSublevel e he hx)
  · exact boundaryPatch x hx finite

end Compactification

section NuclearDisplacements

/-- The actual finite collision-free configuration space after fixing a reference nucleus. -/
abbrev AnchoredConfiguration (m : Molecule) (a : Fin m.nuclei) :=
  {x : Configuration m // x.val a = 0}

private abbrev PairLabel (m : Molecule) := Fin m.nuclei × Fin m.nuclei

private noncomputable def finiteDisplacements {m : Molecule} {a : Fin m.nuclei}
    (x : AnchoredConfiguration m a) (p : PairLabel m) : Spatial :=
  x.val.val p.1 - x.val.val p.2

/-- The compact closure of all labelled displacement vectors with the reference
nucleus anchored. Keeping both orders of each pair does not change the finite
configuration topology. -/
abbrev NuclearCompactification (m : Molecule) (a : Fin m.nuclei) :=
  ↥(closure (range (fun x : AnchoredConfiguration m a => pairDisplacements x.val.val)))

noncomputable def nuclearEmbedding {m : Molecule} {a : Fin m.nuclei}
    (x : AnchoredConfiguration m a) : NuclearCompactification m a :=
  ⟨pairDisplacements x.val.val, subset_closure ⟨x, rfl⟩⟩

private theorem finiteDisplacements_embedding {m : Molecule} {a : Fin m.nuclei} :
    Topology.IsEmbedding (finiteDisplacements (m := m) (a := a)) := by
  let readBack (p : PairLabel m → Spatial) (i : Fin m.nuclei) := p (i, a)
  have hd : Continuous (finiteDisplacements (m := m) (a := a)) := by
    apply continuous_pi
    intro p
    have h₁ : Continuous (fun x : Positions m.nuclei => x p.1) := continuous_apply p.1
    have h₂ : Continuous (fun x : Positions m.nuclei => x p.2) := continuous_apply p.2
    exact (h₁.sub h₂).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hr : Continuous readBack := continuous_pi fun i => continuous_apply (i, a)
  have hcomp : readBack ∘ finiteDisplacements = fun x : AnchoredConfiguration m a => x.val.val := by
    funext x i
    change x.val.val i - x.val.val a = x.val.val i
    rw [x.property, sub_zero]
  apply Topology.IsEmbedding.of_comp hd hr
  rw [hcomp]
  exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

/-- The image of the finite collision-free configurations is open in the
compactification. A finite displacement array in the closure obeys the same
linear displacement identities, so it is reconstructed from one marked column. -/
theorem nuclearEmbedding_isOpenEmbedding (m : Molecule) (a : Fin m.nuclei) :
    Topology.IsOpenEmbedding (nuclearEmbedding (m := m) (a := a)) := by
  let lift : (PairLabel m → Spatial) → (PairLabel m → OnePoint Spatial) :=
    Pi.map (fun _ x => (x : OnePoint Spatial))
  have liftOpen : Topology.IsOpenEmbedding lift :=
    Topology.IsOpenEmbedding.piMap fun _ => OnePoint.isOpenEmbedding_coe
  have liftFormula : lift ∘ finiteDisplacements =
      fun x : AnchoredConfiguration m a => pairDisplacements x.val.val := rfl
  let safe : Set (PairLabel m → Spatial) :=
    ⋂ p : {p : PairLabel m // p.1 ≠ p.2}, {u | u p ≠ 0}
  have safeOpen : IsOpen safe := by
    apply isOpen_iInter_of_finite
    intro p
    exact isOpen_ne.preimage (continuous_apply p.val)
  have rangeFormula : range (nuclearEmbedding (m := m) (a := a)) =
      Subtype.val ⁻¹' (lift '' safe) := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨finiteDisplacements x, mem_iInter.mpr ?_, rfl⟩
      intro p
      exact sub_ne_zero.mpr (fun eq => p.property (x.val.property eq))
    · rintro ⟨u, hu, hq⟩
      have huClosure : u ∈ closure (range (finiteDisplacements (m := m) (a := a))) := by
        rw [liftOpen.isInducing.closure_eq_preimage_closure_image]
        change lift u ∈ closure (lift '' range finiteDisplacements)
        rw [← Set.range_comp, liftFormula, hq]
        exact q.property
      have anchor : u (a, a) = 0 := by
        have hc : IsClosed {v : PairLabel m → Spatial | v (a, a) = 0} :=
          isClosed_eq (continuous_apply (a, a)) continuous_const
        exact closure_minimal (by rintro _ ⟨x, rfl⟩; exact sub_self _) hc huClosure
      have law (i j : Fin m.nuclei) : u (i, j) = u (i, a) - u (j, a) := by
        have hc : IsClosed {v : PairLabel m → Spatial | v (i, j) = v (i, a) - v (j, a)} :=
          isClosed_eq (continuous_apply (i, j))
            ((continuous_apply (i, a)).sub (continuous_apply (j, a)))
        apply closure_minimal _ hc huClosure
        rintro _ ⟨x, rfl⟩
        change x.val.val i - x.val.val j =
          (x.val.val i - x.val.val a) - (x.val.val j - x.val.val a)
        rw [x.property, sub_zero, sub_zero]
      have inj : Function.Injective (fun i => u (i, a)) := by
        intro i j heq
        change u (i, a) = u (j, a) at heq
        by_contra hne
        have nozero := mem_iInter.mp hu ⟨(i, j), hne⟩
        change u (i, j) ≠ 0 at nozero
        apply nozero
        rw [law, heq, sub_self]
      let x : AnchoredConfiguration m a := ⟨⟨fun i => u (i, a), inj⟩, anchor⟩
      refine ⟨x, Subtype.ext ?_⟩
      have hDu : finiteDisplacements x = u := funext fun p => (law p.1 p.2).symm
      change lift (finiteDisplacements x) = q.val
      rw [hDu]
      exact hq
  have embedding : Topology.IsEmbedding (nuclearEmbedding (m := m) (a := a)) :=
    (liftOpen.isEmbedding.comp finiteDisplacements_embedding).codRestrict _ _
  exact ⟨embedding, rangeFormula ▸ (liftOpen.isOpenMap _ safeOpen).preimage continuous_subtype_val⟩

end NuclearDisplacements

end Isomerization
