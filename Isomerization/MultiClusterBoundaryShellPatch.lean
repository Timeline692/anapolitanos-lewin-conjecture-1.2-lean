import Isomerization.MultiClusterPhysicalShellEntry
import Isomerization.TwoClusterBoundaryShellPatch

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

private theorem fixedShapeCentreLayouts_offsets
    {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    {Y W : Configuration m × (ι → Spatial)}
    (hY : Y ∈ fixedShapeCentreLayouts m ν Q) (hW : W ∈ fixedShapeCentreLayouts m ν Q) :
    (fun j => W.1.val j - W.2 (ν j)) = fun j => Y.1.val j - Y.2 (ν j) := by
  funext j
  let a := ν j
  have hj : j ∈ range (nuclearFragmentEmbedding m ν a) := by
    rw [nuclearFragmentEmbedding_range]
    rfl
  obtain ⟨k, hk⟩ := hj
  have hvY := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val k) (hY a)
  have hvW := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val k) (hW a)
  change Y.1.val (nuclearFragmentEmbedding m ν a k) = (Q a).val k + Y.2 a at hvY
  change W.1.val (nuclearFragmentEmbedding m ν a k) = (Q a).val k + W.2 a at hvW
  rw [hk] at hvY hvW
  change W.1.val j - W.2 a = Y.1.val j - Y.2 a
  rw [hvY, hvW, add_sub_cancel_right, add_sub_cancel_right]

private theorem exists_compact_multiClusterShapes_near_offsets
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι) (d : Positions m.nuclei)
    (hd : ∀ a, Function.Injective (fun j => d (nuclearFragmentEmbedding m ν a j))) :
    ∃ K : Set (∀ a, Configuration (nuclearFragment m ν a)), IsCompact K ∧ K.Nonempty ∧
      ∃ ε > 0, ∀ (Y : Configuration m) (centres : ι → Spatial),
        dist (fun j => Y.val j - centres (ν j)) d < ε →
        ∃ Q ∈ K, (Y, centres) ∈ fixedShapeCentreLayouts m ν Q := by
  let G : Set (Positions m.nuclei) := {q | ∀ a : ι,
    Function.Injective (fun j => q (nuclearFragmentEmbedding m ν a j))}
  have hOpen : IsOpen G := by
    have hEq : G = ⋂ a : ι, ⋂ j : Fin (nuclearFragment m ν a).nuclei,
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
          (continuous_apply (nuclearFragmentEmbedding m ν a k)) : IsOpen {q : Positions m.nuclei |
            q (nuclearFragmentEmbedding m ν a j) ≠ q (nuclearFragmentEmbedding m ν a k)})
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen d hd
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  let P : Set (Positions m.nuclei) := closedBall d ε
  have hPG : P ⊆ G := fun _ h => hBall (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (half_lt_self hδ)))
  let shapes (q : P) (a : ι) : Configuration (nuclearFragment m ν a) :=
    ⟨fun j => q.val (nuclearFragmentEmbedding m ν a j), hPG q.property a⟩
  have hShapes : Continuous shapes := by
    apply continuous_pi
    intro a
    have hParts : Continuous (fun q : P => fun j : Fin (nuclearFragment m ν a).nuclei =>
        q.val (nuclearFragmentEmbedding m ν a j)) :=
      continuous_pi fun j => (continuous_apply (nuclearFragmentEmbedding m ν a j)).comp continuous_subtype_val
    exact hParts.subtype_mk _
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_closedBall d ε)
  refine ⟨range shapes, isCompact_range hShapes, ⟨_, mem_range_self ⟨d, mem_closedBall_self hε.le⟩⟩,
    ε, hε, ?_⟩
  intro Y centres hClose
  let q : P := ⟨fun j => Y.val j - centres (ν j), mem_closedBall.mpr hClose.le⟩
  refine ⟨shapes q, mem_range_self q, fun a => ?_⟩
  apply Subtype.ext
  funext j
  change Y.val (nuclearFragmentEmbedding m ν a j) =
    Y.val (nuclearFragmentEmbedding m ν a j) - centres (ν (nuclearFragmentEmbedding m ν a j)) + centres a
  rw [nuclearFragmentEmbedding_label m ν a j, sub_add_cancel]

/-- Far layouts of the same subcritical shapes are joined through the
strict physical sublevel, with the fragment shapes preserved. -/
theorem exists_joinedIn_fixedShapeCentreLayouts_of_subcritical
    {ι : Type*} [Fintype ι] [Nontrivial ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {h : ℝ}
    (hQ : fragmentThreshold (nuclearFragment m ν) Q m.electrons < h) :
    ∃ R, ∀ x ∈ fixedShapeCentreLayouts m ν Q, R ≤ labelledCentreSeparation x.2 →
      ∀ y ∈ fixedShapeCentreLayouts m ν Q, R ≤ labelledCentreSeparation y.2 →
      JoinedIn (fixedShapeCentreLayouts m ν Q ∩ {w | groundEnergy m w.1 < h}) x y := by
  let ε := (h - fragmentThreshold (nuclearFragment m ν) Q m.electrons) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hQ)
  obtain ⟨L, hL, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_at_separation
    m ν m.electrons Q hε
  obtain ⟨B, _, hBound⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν)
    (isCompact_singleton (x := Q))
  let R := max L (2 * B + 1)
  have hR : 0 < R := hL.trans_le (le_max_left _ _)
  refine ⟨R, ?_⟩
  intro x hx hxR y hy hyR
  let d (j : Fin m.nuclei) := x.1.val j - x.2 (ν j)
  have hd (a : ι) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Q a).val j := by
    have hv := congrArg (fun W : Configuration (nuclearFragment m ν a) => W.val j) (hx a)
    change x.1.val (nuclearFragmentEmbedding m ν a j) = (Q a).val j + x.2 a at hv
    dsimp only [d]
    rw [nuclearFragmentEmbedding_label m ν a j, hv, add_sub_cancel_right]
  have hNorm (j : Fin m.nuclei) : ‖d j‖ ≤ B := by
    have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    have h := hd (ν j) k
    rw [hk] at h
    rw [h]
    exact hBound Q (mem_singleton _) (ν j) k
  let C : Set (ι → Spatial) := {c | Pairwise fun a b => R ≤ dist (c a) (c b)}
  let pos (c : C) (j : Fin m.nuclei) := d j + c.val (ν j)
  have hInj (c : C) : Function.Injective (pos c) := by
    intro j k hjk
    by_cases hLabel : ν j = ν k
    · have hSame : d j = d k := add_right_cancel (by simpa only [pos, hLabel] using hjk)
      apply x.1.property
      dsimp only [d] at hSame
      rw [hLabel] at hSame
      exact add_right_cancel (by simpa only [sub_eq_add_neg] using hSame)
    · have hc := c.property hLabel
      have hTriangle := dist_triangle (c.val (ν j)) (pos c j) (c.val (ν k))
      have hLeft : dist (c.val (ν j)) (pos c j) = ‖d j‖ := by
        rw [dist_comm, dist_eq_norm]
        simp only [pos, add_sub_cancel_right]
      have hRight : dist (pos c k) (c.val (ν k)) = ‖d k‖ := by
        rw [dist_eq_norm]
        simp only [pos, add_sub_cancel_right]
      rw [← hjk] at hRight
      exact False.elim (by
        linarith only [hc, hTriangle, hLeft, hRight, hNorm j, hNorm k, le_max_right L (2 * B + 1)])
  let layout (c : C) : Configuration m := ⟨pos c, hInj c⟩
  let pack (c : C) : Configuration m × (ι → Spatial) := (layout c, c.val)
  have hPos : Continuous pos := continuous_pi fun j =>
    continuous_const.add ((continuous_apply (ν j)).comp continuous_subtype_val)
  have hPack : Continuous pack := (hPos.subtype_mk _).prodMk continuous_subtype_val
  have hFragment (c : C) : pack c ∈ fixedShapeCentreLayouts m ν Q := by
    intro a
    apply Subtype.ext
    funext j
    change d (nuclearFragmentEmbedding m ν a j) + c.val (ν (nuclearFragmentEmbedding m ν a j)) =
      (Q a).val j + c.val a
    rw [hd a j, nuclearFragmentEmbedding_label m ν a j]
  have hEnergy (c : C) : groundEnergy m (layout c) < h := by
    have hBound := hUpper (layout c) c.val (hFragment c)
      (fun _ _ hab => (le_max_left L (2 * B + 1)).trans (c.property hab))
    rw [fragmentGroundEnergy_neutral] at hBound
    dsimp only [ε] at hBound
    linarith only [hBound, hQ]
  have hxC : x.2 ∈ C := fun _ _ hab => hxR.trans (labelledCentreSeparation_le_dist x.2 hab)
  have hyC : y.2 ∈ C := fun _ _ hab => hyR.trans (labelledCentreSeparation_le_dist y.2 hab)
  have hxEq : pack ⟨x.2, hxC⟩ = x := by
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    funext j
    exact sub_add_cancel _ _
  have hyEq : pack ⟨y.2, hyC⟩ = y := by
    refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    funext j
    change d j + y.2 (ν j) = y.1.val j
    have hOffsets := congrFun (fixedShapeCentreLayouts_offsets m ν Q hx hy) j
    change y.1.val j - y.2 (ν j) = d j at hOffsets
    rw [← hOffsets, sub_add_cancel]
  obtain ⟨p, hp⟩ := joinedIn_pairwise_separated_centres hR hxC hyC
  let p' : Path (⟨x.2, hxC⟩ : C) ⟨y.2, hyC⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have hxy : JoinedIn (fixedShapeCentreLayouts m ν Q ∩ {w | groundEnergy m w.1 < h})
      (pack ⟨x.2, hxC⟩) (pack ⟨y.2, hyC⟩) :=
    ⟨p'.map hPack, fun t => ⟨hFragment (p' t), hEnergy (p' t)⟩⟩
  simpa only [hxEq, hyEq] using hxy

open private anchor_energy_connection anchorConfiguration_val_fixed
  from Isomerization.TwoClusterBoundaryShellPatch in
set_option maxHeartbeats 5500000 in
/-- Shell entry and physical shape reopening reduce a critical boundary patch
to connecting strict configurations of the exact limiting shapes. Binding at
nearby subcritical shapes is used only for components that reach far layouts. -/
theorem exists_multiClusterBoundaryShellPatch_of_targetConnection
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun y => groundEnergy m y.val) c)
    (hBoundary : x ∉ range nuclearEmbedding)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hBind : let ν := nuclearClusterLabel x
      ∀ P : ∀ a, Configuration (nuclearFragment m ν a),
        fragmentThreshold (nuclearFragment m ν) P m.electrons < c →
        ∀ B : ℝ, ∃ (Y : Configuration m) (centres : NuclearClusterIndex x → Spatial),
          Pairwise (fun a b => B ≤ dist (centres a) (centres b)) ∧
          (Y, centres) ∈ fixedShapeCentreLayouts m ν P ∧
          groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) P m.electrons)
    (hTarget : let ν := nuclearClusterLabel x
      ∃ L : ℝ, ∀ (Y W : Configuration m) (cY cW : NuclearClusterIndex x → Spatial),
        Pairwise (fun a b => L ≤ dist (cY a) (cY b)) →
        Pairwise (fun a b => L ≤ dist (cW a) (cW b)) →
        (Y, cY) ∈ fixedShapeCentreLayouts m ν Q →
        (W, cW) ∈ fixedShapeCentreLayouts m ν Q →
        groundEnergy m Y < c → groundEnergy m W < c →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
          (anchorConfiguration i Y) (anchorConfiguration i W)) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro S
  classical
  let I := NuclearClusterIndex x
  let ν := nuclearClusterLabel x
  letI : Nontrivial I := compactifiedCoulombSublevel_boundary_nontrivial_clusters hx hBoundary
  letI : LinearOrder I := LinearOrder.lift' (fun a : I => a.out) (by
    intro a b hab
    exact (nuclearClusterLabel_out a).symm.trans ((congrArg ν hab).trans (nuclearClusterLabel_out b)))
  have hν : Function.Surjective ν := fun a => ⟨a.out, nuclearClusterLabel_out a⟩
  have hn : 0 < m.electrons := (m.positive i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m.charge j)) (Finset.mem_univ i))
  obtain ⟨Y₀, c₀, _, hShape₀, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  let d (j : Fin m.nuclei) : Spatial := (Y₀ 0).val j - c₀ 0 (ν j)
  have hd₀ (a : I) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Q a).val j := by
    have h := congrArg (fun W : Configuration (nuclearFragment m ν a) => W.val j) (hShape₀ 0 a)
    change (Y₀ 0).val (nuclearFragmentEmbedding m ν a j) = (Q a).val j + c₀ 0 a at h
    dsimp only [d]
    rw [nuclearFragmentEmbedding_label m ν a j, h, add_sub_cancel_right]
  have hd (j : Fin m.nuclei) : x.val (j, (ν j).out) = ↑(d j) := by
    have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    have h := hQ (ν j) k
    have h' := hd₀ (ν j) k
    rw [hk] at h h'
    rw [h, h']
  obtain ⟨K, hK, hne, η, hη, hNear⟩ := exists_compact_multiClusterShapes_near_offsets m ν d (by
    intro a j k hjk
    change d (nuclearFragmentEmbedding m ν a j) = d (nuclearFragmentEmbedding m ν a k) at hjk
    exact (Q a).property (by rwa [hd₀, hd₀] at hjk))
  obtain ⟨s, hs, hNuclearSep⟩ := coulomb_sublevel_nuclear_separation m c
  obtain ⟨S₀, _, enter⟩ :=
    uniform_multiCluster_groundEnergy_shell_entry_of_far_access_on_compact m ν hν hn hK hne
  obtain ⟨T₀, _, reopen⟩ := uniform_groundEnergy_shape_reopening_on_shell m ν hν hn hK hne hs
  obtain ⟨L, hTarget⟩ := hTarget
  let T := max (max S₀ T₀) (2 * L)
  have hST : S₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT : T₀ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hLT : L ≤ T / 2 := by
    have h : 2 * L ≤ T := le_max_right _ _
    linarith only [h]
  obtain ⟨δ, hδ, ε, hε, hReopen⟩ := reopen T hTT
  obtain ⟨U, hU, hxU, hGeom⟩ :=
    exists_nuclearBoundary_markedOffsets_neighbourhood x d hd (lt_min hη hε) (2 * T)
  have hAccess (P : ∀ a, Configuration (nuclearFragment m ν a)) :
      c ≤ fragmentThreshold (nuclearFragment m ν) P m.electrons ∨
      ∃ B, ∀ u ∈ fixedShapeCentreLayouts m ν P,
        B ≤ labelledCentreSeparation u.2 → groundEnergy m u.1 < c →
        ∃ v, JoinedIn (fixedShapeCentreLayouts m ν P ∩ {w | groundEnergy m w.1 < c}) u v ∧
          groundEnergy m v.1 < fragmentThreshold (nuclearFragment m ν) P m.electrons := by
    rcases le_or_gt c (fragmentThreshold (nuclearFragment m ν) P m.electrons) with h | h
    · exact Or.inl h
    obtain ⟨B, hConnect⟩ := exists_joinedIn_fixedShapeCentreLayouts_of_subcritical m ν P h
    obtain ⟨W, cW, hFar, hW, hWE⟩ := hBind P h B
    obtain ⟨a, b, hab, hMin⟩ := labelledCentreSeparation_attained cW
    exact Or.inr ⟨B, fun u hu huB _ =>
      ⟨(W, cW), hConnect u hu huB (W, cW) hW (hMin ▸ hFar hab), hWE⟩⟩
  have hReach (y : AnchoredConfiguration m i) (hyU : nuclearEmbedding y ∈ U) (hy : y ∈ S) :
      ∃ (W : Configuration m) (centres : I → Spatial),
        (W, centres) ∈ fixedShapeCentreLayouts m ν Q ∧
        Pairwise (fun a b => L ≤ dist (centres a) (centres b)) ∧
        groundEnergy m W < c ∧ JoinedIn S y (anchorConfiguration i W) := by
    let centres (a : I) := y.val.val a.out
    have hClose : dist (fun j => y.val.val j - centres (ν j)) d < min η ε := (hGeom y hyU).1
    obtain ⟨a, b, hab, hMin⟩ := labelledCentreSeparation_attained centres
    have hFar : 2 * T ≤ labelledCentreSeparation centres := hMin ▸ ((hGeom y hyU).2 hab).le
    obtain ⟨P, hP, hY⟩ := hNear y.val centres (hClose.trans_le (min_le_left _ _))
    obtain ⟨W, cW, hWRadius, hW, hWE, hYtoW⟩ :=
      enter T hST P hP y.val centres hFar hY c hy (hAccess P)
    have hSame := fixedShapeCentreLayouts_offsets m ν P (W := (W, cW)) hY hW
    have hCloseW : dist (fun j => W.val j - cW (ν j)) d < ε :=
      (congrArg (fun u => dist u d) hSame).trans_lt (hClose.trans_le (min_le_right _ _))
    obtain ⟨V, cV, hV, hVSep, hVLevel, hWtoV⟩ := hReopen
      (labelledCentreSeparation cW) hWRadius P hP W cW d c hW
      (fun j k hjk _ => hNuclearSep W hWE.le j k hjk)
      (fun _ _ hab => labelledCentreSeparation_le_dist cW hab)
      (labelledCentreSeparation_attained cW) hWE.le hCloseW
    have hVShape : (V, cV) ∈ fixedShapeCentreLayouts m ν Q := by
      intro a
      apply Subtype.ext
      funext j
      change V.val (nuclearFragmentEmbedding m ν a j) = (Q a).val j + cV a
      rw [hV, hd₀ a j, nuclearFragmentEmbedding_label m ν a j]
    have hJoin := anchor_energy_connection i (hYtoW.trans hWtoV)
    rw [anchorConfiguration_val_fixed] at hJoin
    exact ⟨V, cV, hVShape, fun _ _ hab => hLT.trans (hVSep _ _ hab),
      hVLevel.trans_le (sub_le_self _ (half_pos hδ).le), hJoin⟩
  refine ⟨U, hU, hxU, ?_⟩
  rintro _ ⟨hyU, y, hy, rfl⟩ _ ⟨hzU, z, hz, rfl⟩
  obtain ⟨Y, cY, hY, hSY, hYLevel, hYjoin⟩ := hReach y hyU hy
  obtain ⟨W, cW, hW, hSW, hWLevel, hWjoin⟩ := hReach z hzU hz
  have hMiddle := hTarget Y W cY cW hSY hSW hY hW hYLevel hWLevel
  exact ((nuclearEmbedding_isOpenEmbedding m i).isInducing.joinedIn_image hy hz).mpr
    ((hYjoin.trans hMiddle).trans hWjoin.symm)

end Isomerization
