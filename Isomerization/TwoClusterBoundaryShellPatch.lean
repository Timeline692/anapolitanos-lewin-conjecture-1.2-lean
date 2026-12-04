import Isomerization.CoulombSubcriticalBoundaryPatch
import Isomerization.GroundBoundaryShapeReopening
import Isomerization.TwoClusterNeutralBoundary
import Isomerization.TwoClusterRelativeLayout
import Isomerization.TwoClusterUnconditionalShellEntry

open Metric Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

/-- A literal compactification neighbourhood controls all labelled
offsets and forces the marked centres to be far apart. -/
theorem exists_nuclearBoundary_markedOffsets_neighbourhood
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (d : Positions m.nuclei)
    (hd : ∀ j, x.val (j, (nuclearClusterLabel x j).out) = ↑(d j))
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y : AnchoredConfiguration m i, nuclearEmbedding y ∈ U →
        dist (fun j => y.val.val j - y.val.val (nuclearClusterLabel x j).out) d < ε ∧
        Pairwise fun a b : NuclearClusterIndex x => R < dist (y.val.val a.out) (y.val.val b.out) := by
  classical
  let J := NuclearClusterIndex x
  let ν := nuclearClusterLabel x
  let Small (j : Fin m.nuclei) : Set (OnePoint Spatial) :=
    (fun z : Spatial => (z : OnePoint Spatial)) '' ball (d j) ε
  let Far : Set (OnePoint Spatial) := ((fun z : Spatial => (z : OnePoint Spatial)) '' closedBall 0 R)ᶜ
  let SmallOpen (j : Fin m.nuclei) : Set (NuclearCompactification m i) :=
    (fun y => y.val (j, (ν j).out)) ⁻¹' Small j
  let FarOpen (a b : J) : Set (NuclearCompactification m i) :=
    if a = b then univ else (fun y => y.val (a.out, b.out)) ⁻¹' Far
  let U := (⋂ j, SmallOpen j) ∩ ⋂ a, ⋂ b, FarOpen a b
  have hFarOpen : IsOpen Far :=
    ((isCompact_closedBall (0 : Spatial) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
    · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).preimage
        ((continuous_apply _).comp continuous_subtype_val)
    · by_cases h : a = b
      · simpa only [FarOpen, if_pos h] using (isOpen_univ : IsOpen (univ : Set (NuclearCompactification m i)))
      · simpa only [FarOpen, if_neg h] using hFarOpen.preimage ((continuous_apply _).comp continuous_subtype_val)
  have hx : x ∈ U := by
    refine ⟨mem_iInter.mpr fun j => ?_, mem_iInter.mpr fun a => mem_iInter.mpr fun b => ?_⟩
    · change x.val (j, (ν j).out) ∈ Small j
      rw [hd j]
      exact ⟨d j, mem_ball_self hε, rfl⟩
    · by_cases hab : a = b
      · simp [FarOpen, hab]
      · have hInfty : x.val (a.out, b.out) = OnePoint.infty := by
          by_contra hne
          obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
          exact hab ((nuclearClusterLabel_out a).symm.trans
            (((nuclearClusterLabel_eq_iff x).mpr ⟨z, hz.symm⟩).trans (nuclearClusterLabel_out b)))
        simp only [FarOpen, if_neg hab, mem_preimage, hInfty]
        rintro ⟨_, _, h⟩
        exact OnePoint.coe_ne_infty _ h
  refine ⟨U, hU, hx, fun y hy => ⟨(dist_pi_lt_iff hε).mpr (fun j => ?_), ?_⟩⟩
  · obtain ⟨v, hv, hEq⟩ := mem_iInter.mp hy.1 j
    have hV : v = y.val.val j - y.val.val (ν j).out := OnePoint.coe_injective hEq
    exact mem_ball.mp (hV ▸ hv)
  · intro a b hab
    have hAB := mem_iInter.mp (mem_iInter.mp hy.2 a) b
    simp only [FarOpen, if_neg hab] at hAB
    by_contra! hnot
    apply hAB
    refine ⟨y.val.val a.out - y.val.val b.out, ?_, rfl⟩
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hnot

private theorem anchorConfiguration_val_fixed {m : Molecule} {i : Fin m.nuclei}
    (Y : AnchoredConfiguration m i) : anchorConfiguration i Y.val = Y := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change Y.val.val j + -Y.val.val i = Y.val.val j
  rw [Y.property, neg_zero, add_zero]

private theorem anchorConfiguration_translate_eq {m : Molecule} (i : Fin m.nuclei)
    (Y : Configuration m) (v : Spatial) :
    anchorConfiguration i (translate m v Y) = anchorConfiguration i Y := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change Y.val j + v + -(Y.val i + v) = Y.val j + -Y.val i
  abel

private theorem anchor_energy_connection {m : Molecule} (i : Fin m.nuclei) {c : ℝ}
    {Y Z : Configuration m} (h : JoinedIn {W | groundEnergy m W ≤ c} Y Z) :
    JoinedIn {W : AnchoredConfiguration m i | groundEnergy m W.val ≤ c}
      (anchorConfiguration i Y) (anchorConfiguration i Z) :=
  (h.map (continuous_anchorConfiguration i)).mono (by
    rintro _ ⟨W, hW, rfl⟩
    simpa only [mem_setOf_eq, groundEnergy_anchorConfiguration] using hW)

private theorem pairwise_dist_bool {R : ℝ} {v : Bool → Spatial}
    (hv : R ≤ dist (v true) (v false)) : Pairwise fun a b => R ≤ dist (v a) (v b) := by
  intro a b hab
  cases a <;> cases b
  · exact (hab rfl).elim
  · rw [dist_comm]
    exact hv
  · exact hv
  · exact (hab rfl).elim

set_option maxHeartbeats 2500000 in
/-- An exterior bound for the fixed shapes connects their corrected
layouts while preserving the absolute anchoring convention. -/
theorem joinedIn_anchoredCoulomb_of_twoClusterExterior
    (m : Molecule) (i : Fin m.nuclei) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {c L R : ℝ}
    (hR : 0 < R) (hLR : L < R) (F : Spatial → Configuration m)
    (hF : ContinuousOn F {z | L < ‖z‖})
    (hLayout : ∀ z, L < ‖z‖ → ∀ a, nuclearFragmentConfiguration m (F z) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre z a) (Z a))
    (hUpper : ∀ z, R ≤ ‖z‖ → groundEnergy m (F z) ≤ c)
    (Y₁ Y₂ : Configuration m) (c₁ c₂ : Bool → Spatial)
    (h₁ : ∀ a, nuclearFragmentConfiguration m Y₁ ν a = translate (nuclearFragment m ν a) (c₁ a) (Z a))
    (h₂ : ∀ a, nuclearFragmentConfiguration m Y₂ ν a = translate (nuclearFragment m ν a) (c₂ a) (Z a))
    (hs₁ : R ≤ dist (c₁ true) (c₁ false)) (hs₂ : R ≤ dist (c₂ true) (c₂ false)) :
    JoinedIn {W : AnchoredConfiguration m i | groundEnergy m W.val ≤ c}
      (anchorConfiguration i Y₁) (anchorConfiguration i Y₂) := by
  let C := {v : Bool → Spatial | Pairwise fun a b => R ≤ dist (v a) (v b)}
  have hPair (v : Bool → Spatial) (hv : R ≤ dist (v true) (v false)) : v ∈ C := pairwise_dist_bool hv
  let rel (v : Bool → Spatial) := v true - v false
  have hRel : Continuous rel := (continuous_apply true).sub (continuous_apply false)
  have hNorm (v : Bool → Spatial) : ‖rel v‖ = dist (v true) (v false) := (dist_eq_norm _ _).symm
  have hC := joinedIn_pairwise_separated_centres hR (hPair c₁ hs₁) (hPair c₂ hs₂)
  have hRelSep : rel '' C ⊆ {z | L < ‖z‖} := by
    rintro _ ⟨v, hv, rfl⟩
    exact hLR.trans_le ((hv (i := true) (j := false) (by decide)).trans_eq (hNorm v).symm)
  have hMid : JoinedIn {W | groundEnergy m W ≤ c} (F (rel c₁)) (F (rel c₂)) := by
    apply ((hC.map hRel).map_continuousOn (hF.mono hRelSep)).mono
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hUpper _ ((hv (i := true) (j := false) (by decide)).trans_eq (hNorm v).symm)
  have hY₁ := eq_translate_of_twoClusterRelativeLayout m ν Z Y₁ (F (rel c₁)) c₁ rfl h₁
    (hLayout _ (hRelSep ⟨c₁, hPair c₁ hs₁, rfl⟩))
  have hY₂ := eq_translate_of_twoClusterRelativeLayout m ν Z Y₂ (F (rel c₂)) c₂ rfl h₂
    (hLayout _ (hRelSep ⟨c₂, hPair c₂ hs₂, rfl⟩))
  rw [hY₁, hY₂, anchorConfiguration_translate_eq, anchorConfiguration_translate_eq]
  exact anchor_energy_connection i hMid

private theorem exists_compact_clusterShapes_near_offsets
    (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Positions m.nuclei)
    (hd : ∀ a, Function.Injective (fun j => d (nuclearFragmentEmbedding m ν a j))) :
    ∃ K : Set (∀ a, Configuration (nuclearFragment m ν a)), IsCompact K ∧ K.Nonempty ∧
      ∃ ε > 0, ∀ (Y : Configuration m) (centres : Bool → Spatial),
        dist (fun j => Y.val j - centres (ν j)) d < ε →
        ∃ Q ∈ K, ∀ a, nuclearFragmentConfiguration m Y ν a =
          translate (nuclearFragment m ν a) (centres a) (Q a) := by
  let G : Set (Positions m.nuclei) := {q | ∀ a : Bool,
    Function.Injective (fun j => q (nuclearFragmentEmbedding m ν a j))}
  have hOpen : IsOpen G := by
    have hEq : G = ⋂ a : Bool, ⋂ j : Fin (nuclearFragment m ν a).nuclei,
        ⋂ k : Fin (nuclearFragment m ν a).nuclei,
          {q | j = k ∨ q (nuclearFragmentEmbedding m ν a j) ≠ q (nuclearFragmentEmbedding m ν a k)} := by
      ext q
      simp only [G, mem_setOf_eq, mem_iInter]
      exact ⟨fun h a j k => or_iff_not_imp_right.mpr fun hne => h a (not_ne_iff.mp hne),
        fun h a j k hjk => (h a j k).resolve_right (not_not_intro hjk)⟩
    rw [hEq]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
    by_cases h : j = k
    · simpa only [h, true_or, setOf_true] using (isOpen_univ : IsOpen (univ : Set (Positions m.nuclei)))
    · simpa only [h, false_or] using
        (isOpen_ne_fun (continuous_apply (nuclearFragmentEmbedding m ν a j))
          (continuous_apply (nuclearFragmentEmbedding m ν a k)) :
          IsOpen {q : Positions m.nuclei |
            q (nuclearFragmentEmbedding m ν a j) ≠ q (nuclearFragmentEmbedding m ν a k)})
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen d hd
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  let P : Set (Positions m.nuclei) := closedBall d ε
  have hPG : P ⊆ G := fun _ h => hBall (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self hδ)))
  let shapes (q : P) (a : Bool) : Configuration (nuclearFragment m ν a) :=
    ⟨fun j => q.val (nuclearFragmentEmbedding m ν a j), hPG q.property a⟩
  have hShapes : Continuous shapes := by
    apply continuous_pi
    intro a
    have hParts : Continuous (fun q : P => fun j : Fin (nuclearFragment m ν a).nuclei =>
        q.val (nuclearFragmentEmbedding m ν a j)) :=
      continuous_pi fun j => (continuous_apply (nuclearFragmentEmbedding m ν a j)).comp continuous_subtype_val
    exact hParts.subtype_mk _
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_closedBall d ε)
  refine ⟨range shapes, isCompact_range hShapes,
    ⟨shapes ⟨d, mem_closedBall_self hε.le⟩, mem_range_self _⟩, ε, hε, ?_⟩
  intro Y centres hClose
  let q : P := ⟨fun j => Y.val j - centres (ν j), mem_closedBall.mpr hClose.le⟩
  refine ⟨shapes q, mem_range_self q, fun a => ?_⟩
  apply Subtype.ext
  funext j
  change Y.val (nuclearFragmentEmbedding m ν a j) =
    Y.val (nuclearFragmentEmbedding m ν a j) - centres (ν (nuclearFragmentEmbedding m ν a j)) + centres a
  rw [nuclearFragmentEmbedding_label m ν a j, sub_add_cancel]

private theorem sameOffsets_of_same_clusterShapes
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (Y W : Configuration m) (cY cW : Bool → Spatial)
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a))
    (hW : ∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) :
    (fun j => W.val j - cW (ν j)) = fun j => Y.val j - cY (ν j) := by
  funext j
  let a := ν j
  have hj : j ∈ range (nuclearFragmentEmbedding m ν a) := by
    rw [nuclearFragmentEmbedding_range]
    rfl
  obtain ⟨k, hk⟩ := hj
  have hvY := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val k) (hY a)
  have hvW := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val k) (hW a)
  change Y.val (nuclearFragmentEmbedding m ν a k) = (Q a).val k + cY a at hvY
  change W.val (nuclearFragmentEmbedding m ν a k) = (Q a).val k + cW a at hvW
  rw [hk] at hvY hvW
  change W.val j - cW a = Y.val j - cY a
  rw [hvY, hvW, add_sub_cancel_right, add_sub_cancel_right]

open private nuclearFragmentConfiguration_relabel relabelFragmentShape_translate
  from Isomerization.TwoClusterNeutralBoundary in
set_option maxHeartbeats 7000000 in
/-- A shell entrance followed by shape reopening reaches the fixed
target shapes with strict energy. Connections between such strict
target layouts therefore give the closed boundary splice. -/
theorem exists_twoClusterBoundaryShellPatch_of_shellEntry_and_targetConnection
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hShell :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      ∀ {K : Set (∀ a, Configuration (nuclearFragment m ν a))}, IsCompact K → K.Nonempty →
        ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ T ≥ S₀, ∀ P ∈ K,
          ∀ (Y : Configuration m) (centres : Bool → Spatial),
            T ≤ dist (centres false) (centres true) →
            (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (centres a) (P a)) →
            groundEnergy m Y ≤ c →
            ∃ (W : Configuration m) (centres' : Bool → Spatial),
              dist (centres' false) (centres' true) ∈ Icc T (2 * T) ∧
              (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (centres' a) (P a)) ∧
              groundEnergy m W ≤ c ∧ JoinedIn {V | groundEnergy m V ≤ c} Y W)
    (hTarget :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
      ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
        L ≤ dist (cY true) (cY false) →
        L ≤ dist (cW true) (cW false) →
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Z a)) →
        (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Z a)) →
        groundEnergy m Y < c → groundEnergy m W < c →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
          (anchorConfiguration i Y) (anchorConfiguration i W)) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro S
  let ν₀ := nuclearClusterLabel x
  let ν := ξ.symm ∘ ν₀
  let Z := relabelFragmentShape m ν₀ ξ Q
  have hSurj : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  have hn : 0 < m.electrons := (m.positive i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m.charge j)) (Finset.mem_univ i))
  obtain ⟨Y₀, c₀, _, hShape₀, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  let base := Y₀ 0
  let cBase := c₀ 0
  let d (j : Fin m.nuclei) : Spatial := base.val j - cBase (ν₀ j)
  have hd₀ (a : NuclearClusterIndex x) (j : Fin (nuclearFragment m ν₀ a).nuclei) :
      d (nuclearFragmentEmbedding m ν₀ a j) = (Q a).val j := by
    have h := congrArg (fun V : Configuration (nuclearFragment m ν₀ a) => V.val j) (hShape₀ 0 a)
    change base.val (nuclearFragmentEmbedding m ν₀ a j) = (Q a).val j + cBase a at h
    change base.val (nuclearFragmentEmbedding m ν₀ a j) - cBase (ν₀ (nuclearFragmentEmbedding m ν₀ a j)) = _
    rw [h, nuclearFragmentEmbedding_label m ν₀ a j, add_sub_cancel_right]
  have hd (j : Fin m.nuclei) : x.val (j, (ν₀ j).out) = ↑(d j) := by
    have hj : j ∈ range (nuclearFragmentEmbedding m ν₀ (ν₀ j)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    have h := hQ (ν₀ j) k
    have h' := hd₀ (ν₀ j) k
    rw [hk] at h h'
    exact h.trans (congrArg (fun v : Spatial => (v : OnePoint Spatial)) h'.symm)
  have hBase (a : Bool) : nuclearFragmentConfiguration m base ν a =
      translate (nuclearFragment m ν a) (cBase (ξ a)) (Z a) := by
    calc
      _ = relabelFragmentShape m ν₀ ξ (nuclearFragmentConfiguration m base ν₀) a :=
        nuclearFragmentConfiguration_relabel m base ν₀ ξ a
      _ = relabelFragmentShape m ν₀ ξ (fun b => translate (nuclearFragment m ν₀ b) (cBase b) (Q b)) a :=
        congrArg (fun V => relabelFragmentShape m ν₀ ξ V a) (funext (hShape₀ 0))
      _ = _ := relabelFragmentShape_translate m ν₀ ξ Q cBase a
  have hdZ (a : Bool) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Z a).val j := by
    have h := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val j) (hBase a)
    change base.val (nuclearFragmentEmbedding m ν a j) = (Z a).val j + cBase (ξ a) at h
    have hLab := congrArg ξ (nuclearFragmentEmbedding_label m ν a j)
    change ξ (ξ.symm (ν₀ (nuclearFragmentEmbedding m ν a j))) = ξ a at hLab
    rw [ξ.apply_symm_apply] at hLab
    change base.val (nuclearFragmentEmbedding m ν a j) - cBase (ν₀ (nuclearFragmentEmbedding m ν a j)) = _
    rw [h, hLab, add_sub_cancel_right]
  obtain ⟨K, hK, hne, η, hη, hNear⟩ := exists_compact_clusterShapes_near_offsets m ν d (fun a j k h => by
    change d (nuclearFragmentEmbedding m ν a j) = d (nuclearFragmentEmbedding m ν a k) at h
    exact (Z a).property (by rwa [hdZ, hdZ] at h))
  obtain ⟨s, hs, hNuclearSep⟩ := coulomb_sublevel_nuclear_separation m c
  obtain ⟨S₀, _, enter⟩ := hShell hK hne
  obtain ⟨T₀, _, reopen⟩ := uniform_groundEnergy_shape_reopening_on_shell m ν hSurj hn hK hne hs
  obtain ⟨L, hTarget⟩ := hTarget
  let T := max (max S₀ T₀) (2 * L)
  have hST : S₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT : T₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hLT : L ≤ T / 2 := by
    have h : 2 * L ≤ T := le_max_right _ _
    linarith only [h]
  obtain ⟨δ, hδ, ε, hε, hReopen⟩ := reopen T hTT
  obtain ⟨U, hU, hxU, hGeom⟩ := exists_nuclearBoundary_markedOffsets_neighbourhood x d hd (lt_min hη hε) T
  have hReach (y : AnchoredConfiguration m i) (hyU : nuclearEmbedding y ∈ U) (hy : y ∈ S) :
      ∃ (W : Configuration m) (centres : Bool → Spatial),
        (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (centres a) (Z a)) ∧
        T / 2 ≤ dist (centres true) (centres false) ∧
        groundEnergy m W < c ∧
        JoinedIn S y (anchorConfiguration i W) := by
    let centres (a : Bool) := y.val.val (ξ a).out
    have hClose : dist (fun j => y.val.val j - centres (ν j)) d < min η ε := by
      simpa only [centres, ν, Function.comp_apply, Equiv.apply_symm_apply] using (hGeom y hyU).1
    have hFar : T ≤ dist (centres false) (centres true) :=
      ((hGeom y hyU).2 (fun h => Bool.false_ne_true (ξ.injective h))).le
    obtain ⟨P, hP, hY⟩ := hNear y.val centres (hClose.trans_le (min_le_left _ _))
    obtain ⟨W, cW, hWRadius, hW, hWE, hYtoW⟩ :=
      enter T hST P hP y.val centres hFar hY hy
    let r := dist (cW false) (cW true)
    have hSame := sameOffsets_of_same_clusterShapes m ν P y.val W centres cW hY hW
    have hCloseW : dist (fun j => W.val j - cW (ν j)) d < ε :=
      (congrArg (fun u => dist u d) hSame).trans_lt (hClose.trans_le (min_le_right _ _))
    have hPair : Pairwise fun a b => r ≤ dist (cW a) (cW b) := by
      apply pairwise_dist_bool
      rw [dist_comm]
    obtain ⟨V, cV, hV, hVSep, hVLevel, hWtoV⟩ := hReopen r hWRadius P hP W cW d c hW
      (fun j k hjk _ => hNuclearSep W hWE j k hjk) (fun _ _ hab => hPair hab)
      ⟨false, true, by decide, rfl⟩ hWE hCloseW
    have hVShape (a : Bool) : nuclearFragmentConfiguration m V ν a =
        translate (nuclearFragment m ν a) (cV a) (Z a) := by
      apply Subtype.ext
      funext j
      change V.val (nuclearFragmentEmbedding m ν a j) = (Z a).val j + cV a
      rw [hV, hdZ, nuclearFragmentEmbedding_label m ν a j]
    have hJoin := anchor_energy_connection i (hYtoW.trans hWtoV)
    rw [anchorConfiguration_val_fixed] at hJoin
    exact ⟨V, cV, hVShape, hVSep true false (by decide),
      hVLevel.trans_le (sub_le_self _ (half_pos hδ).le), hJoin⟩
  refine ⟨U, hU, hxU, ?_⟩
  rintro _ ⟨hyU, y, hy, rfl⟩ _ ⟨hzU, z, hz, rfl⟩
  obtain ⟨Y, centresY, hY, hSY, hYLevel, hYjoin⟩ := hReach y hyU hy
  obtain ⟨W, centresW, hW, hSW, hWLevel, hWjoin⟩ := hReach z hzU hz
  have hMiddle := hTarget Y W centresY centresW (hLT.trans hSY) (hLT.trans hSW) hY hW hYLevel hWLevel
  exact ((nuclearEmbedding_isOpenEmbedding m i).isInducing.joinedIn_image hy hz).mpr
    ((hYjoin.trans hMiddle).trans hWjoin.symm)

set_option maxHeartbeats 3500000 in
/-- An exterior bound at the target shapes connects the strict layouts
reached by shell entry and reopening. -/
theorem exists_twoClusterBoundaryShellPatch_of_shellEntry
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hShell :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      ∀ {K : Set (∀ a, Configuration (nuclearFragment m ν a))}, IsCompact K → K.Nonempty →
        ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ T ≥ S₀, ∀ P ∈ K,
          ∀ (Y : Configuration m) (centres : Bool → Spatial),
            T ≤ dist (centres false) (centres true) →
            (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (centres a) (P a)) →
            groundEnergy m Y ≤ c →
            ∃ (W : Configuration m) (centres' : Bool → Spatial),
              dist (centres' false) (centres' true) ∈ Icc T (2 * T) ∧
              (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (centres' a) (P a)) ∧
              groundEnergy m W ≤ c ∧ JoinedIn {V | groundEnergy m V ≤ c} Y W)
    (hTarget :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
      ∃ L : ℝ, ∀ (Y : Configuration m) (centres : Bool → Spatial),
        L ≤ dist (centres true) (centres false) →
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (centres a) (Z a)) →
        groundEnergy m Y ≤ c) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  apply exists_twoClusterBoundaryShellPatch_of_shellEntry_and_targetConnection x Q hQ ξ hShell
  intro ν Z
  obtain ⟨L, hTarget⟩ := hTarget
  obtain ⟨Y₀, _, _, _, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  obtain ⟨B, hB, F, hF, hFLayout⟩ := exists_twoClusterRelativeLayout m ν Z (Y₀ 0)
  let R := max (B + 1) L
  have hBR : B < R := (lt_add_one B).trans_le (le_max_left _ _)
  have hUpper (v : Spatial) (hv : R ≤ ‖v‖) : groundEnergy m (F v) ≤ c := by
    apply hTarget (F v) (twoClusterRelativeCentre v) _ (hFLayout v (hBR.trans_le hv))
    rw [dist_twoClusterRelativeCentre v (by decide : true ≠ false)]
    exact (le_max_right _ _).trans hv
  refine ⟨R, fun Y W cY cW hsY hsW hY hW _ _ => ?_⟩
  exact joinedIn_anchoredCoulomb_of_twoClusterExterior m i ν Z
    (hB.trans hBR) hBR F hF hFLayout hUpper Y W cY cW hY hW hsY hsW

/-- At a two-cluster boundary, the fixed-target connection is the only
additional input to shell entry and shape reopening. -/
theorem exists_twoClusterBoundaryShellPatch_of_targetConnection
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hTarget :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
      ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
        L ≤ dist (cY true) (cY false) →
        L ≤ dist (cW true) (cW false) →
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Z a)) →
        (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Z a)) →
        groundEnergy m Y < c → groundEnergy m W < c →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
          (anchorConfiguration i Y) (anchorConfiguration i W)) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  apply exists_twoClusterBoundaryShellPatch_of_shellEntry_and_targetConnection x Q hQ ξ ?_ hTarget
  intro ν K hK hne
  have hν : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  exact uniform_twoCluster_groundEnergy_shell_entry_on_compact m ν hν c hK hne

end Isomerization
