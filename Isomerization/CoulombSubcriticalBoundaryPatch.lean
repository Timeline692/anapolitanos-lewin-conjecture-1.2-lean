import Isomerization.NuclearFixedShapeRealization
import Isomerization.NuclearPaths

open Filter Metric Set
open scoped BigOperators Topology unitInterval

noncomputable section
namespace Isomerization

private theorem dist_smul_centres (s : ℝ) (hs : 0 ≤ s) (a b : Spatial) :
    dist (s • a) (s • b) = s * dist a b := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, dist_eq_norm]

set_option maxHeartbeats 2000000 in
/-- Any two labelled configurations of centres with the prescribed
minimum separation are connected through centres with the same separation. -/
theorem joinedIn_pairwise_separated_centres {ι : Type*} [Fintype ι]
    {R : ℝ} (hR : 0 < R) {a b : ι → Spatial}
    (ha : Pairwise fun i j => R ≤ dist (a i) (a j))
    (hb : Pairwise fun i j => R ≤ dist (b i) (b j)) :
    JoinedIn {c : ι → Spatial | Pairwise fun i j => R ≤ dist (c i) (c j)} a b := by
  classical
  let e := Fintype.equivFin ι
  let M : Molecule := ⟨Fintype.card ι, fun _ => 1, fun _ => Nat.zero_lt_one⟩
  have hInj {v : ι → Spatial} (hv : Pairwise fun i j => R ≤ dist (v i) (v j)) :
      Function.Injective v := by
    intro i j h
    by_contra hne
    simpa only [h, dist_self, not_le.mpr hR] using hv hne
  let A : Configuration M := ⟨a ∘ e.symm, (hInj ha).comp e.symm.injective⟩
  let B : Configuration M := ⟨b ∘ e.symm, (hInj hb).comp e.symm.injective⟩
  obtain ⟨p⟩ := configuration_joined A B
  let path (t : I) (i : ι) := (p t).val (e i)
  have hPath : Continuous path :=
    continuous_pi fun i => (continuous_apply (e i)).comp (continuous_subtype_val.comp p.continuous)
  have hStart : path 0 = a := by
    funext i
    simp only [path, p.source, A, Function.comp_apply, e.symm_apply_apply]
  have hEnd : path 1 = b := by
    funext i
    simp only [path, p.target, B, Function.comp_apply, e.symm_apply_apply]
  have hSmall (i j : ι) : ∃ δ : ℝ, 0 < δ ∧ (i ≠ j → ∀ t, δ ≤ dist (path t i) (path t j)) := by
    by_cases hij : i = j
    · exact ⟨1, zero_lt_one, fun h => (h hij).elim⟩
    · have hD : Continuous (fun t : I => dist (path t i) (path t j)) :=
        ((continuous_apply i).comp hPath).dist ((continuous_apply j).comp hPath)
      obtain ⟨d, ⟨t₀, ht₀⟩, hd⟩ := (isCompact_range hD).exists_isLeast (range_nonempty _)
      refine ⟨d, ?_, fun _ t => hd ⟨t, rfl⟩⟩
      rw [← ht₀]
      exact dist_pos.mpr (fun h => hij (e.injective ((p t₀).property h)))
  choose δ hδ hSmall using hSmall
  let scale : ℝ := 1 + ∑ i, ∑ j, R / δ i j
  have hTerm (i j : ι) : 0 ≤ R / δ i j := div_nonneg hR.le (hδ i j).le
  have hScale : 1 ≤ scale := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hTerm i j)
  have hScale₀ : 0 ≤ scale := zero_le_one.trans hScale
  have hBig (i j : ι) : R ≤ scale * δ i j := by
    apply (div_le_iff₀ (hδ i j)).mp
    calc
      _ ≤ ∑ k, R / δ i k := Finset.single_le_sum (fun k _ => hTerm i k) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ k, R / δ l k := Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg fun k _ => hTerm l k) (Finset.mem_univ i)
      _ ≤ scale := le_add_of_nonneg_left zero_le_one
  let W := {c : ι → Spatial | Pairwise fun i j => R ≤ dist (c i) (c j)}
  have hExpand (v : ι → Spatial) (hv : v ∈ W) : JoinedIn W v (scale • v) := by
    let f (t : I) : ℝ := 1 + (scale - 1) * (t : ℝ)
    have hF : Continuous f := continuous_const.add (continuous_const.mul continuous_subtype_val)
    have hf (t : I) : 1 ≤ f t := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hScale) t.property.1)
    let p₁ : Path v (scale • v) := ⟨⟨fun t => f t • v, hF.smul continuous_const⟩,
      by simp [f], by simp [f]⟩
    refine ⟨p₁, fun t i j hij => ?_⟩
    change R ≤ dist (f t • v i) (f t • v j)
    rw [dist_smul_centres _ (zero_le_one.trans (hf t))]
    exact (hv hij).trans (le_mul_of_one_le_left dist_nonneg (hf t))
  let p₂ : Path (scale • a) (scale • b) := ⟨⟨fun t => scale • path t, continuous_const.smul hPath⟩,
    congrArg (scale • ·) hStart, congrArg (scale • ·) hEnd⟩
  have hMid : JoinedIn W (scale • a) (scale • b) := by
    refine ⟨p₂, fun t i j hij => ?_⟩
    change R ≤ dist (scale • path t i) (scale • path t j)
    rw [dist_smul_centres _ hScale₀]
    exact (hBig i j).trans (mul_le_mul_of_nonneg_left (hSmall i j hij t) hScale₀)
  exact ((hExpand a ha).trans hMid).trans (hExpand b hb).symm

private def subcriticalNuclearIndex {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → ι) :
    (Σ a, Fin (nuclearFragment m ν a).nuclei) ≃ Fin m.nuclei :=
  Equiv.ofBijective (fun p => nuclearFragmentEmbedding m ν p.1 p.2) ⟨by
    rintro ⟨a, j⟩ ⟨b, k⟩ h
    have hab : a = b := (nuclearFragmentEmbedding_label m ν a j).symm.trans
      ((congrArg ν h).trans (nuclearFragmentEmbedding_label m ν b k))
    subst b
    exact congrArg (Sigma.mk a) ((nuclearFragmentEmbedding m ν a).injective h), by
    intro j
    have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    exact ⟨⟨ν j, k⟩, hk⟩⟩

set_option maxHeartbeats 5500000 in
/-- At a boundary shape with dissociation threshold strictly below the
energy level, all sufficiently close finite configurations are joined
through the actual strict Coulomb sublevel. -/
theorem exists_coulombSubcriticalBoundaryPatch
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hStrict : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons < c) :
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y z : AnchoredConfiguration m i, nuclearEmbedding y ∈ U → nuclearEmbedding z ∈ U →
        JoinedIn {q : AnchoredConfiguration m i | groundEnergy m q.val < c} y z := by
  classical
  let J := NuclearClusterIndex x
  let ν := nuclearClusterLabel x
  letI : Nonempty J := ⟨ν i⟩
  let e := subcriticalNuclearIndex m ν
  let d (j : Fin m.nuclei) : Spatial := (Q (e.symm j).1).val (e.symm j).2
  have hIndex (a : J) (j : Fin (nuclearFragment m ν a).nuclei) :
      e ⟨a, j⟩ = nuclearFragmentEmbedding m ν a j := rfl
  have hD (a : J) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Q a).val j := by
    rw [← hIndex]
    change (Q (e.symm (e ⟨a, j⟩)).1).val (e.symm (e ⟨a, j⟩)).2 = _
    rw [e.symm_apply_apply]
  let G : Set (Positions m.nuclei) := {q | ∀ a : J,
    Function.Injective (fun j => q (nuclearFragmentEmbedding m ν a j))}
  have hGOpen : IsOpen G := by
    have hEq : G = ⋂ a : J, ⋂ j : Fin (nuclearFragment m ν a).nuclei,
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
  have hdG : d ∈ G := by
    intro a j k h
    change d (nuclearFragmentEmbedding m ν a j) = d (nuclearFragmentEmbedding m ν a k) at h
    exact (Q a).property (by rwa [hD, hD] at h)
  let shape (q : G) (a : J) : Configuration (nuclearFragment m ν a) :=
    ⟨fun j => q.val (nuclearFragmentEmbedding m ν a j), q.property a⟩
  have hShape : Continuous shape := by
    apply continuous_pi
    intro a
    have hParts : Continuous (fun q : G => fun j : Fin (nuclearFragment m ν a).nuclei =>
        q.val (nuclearFragmentEmbedding m ν a j)) :=
      continuous_pi fun j => (continuous_apply (nuclearFragmentEmbedding m ν a j)).comp continuous_subtype_val
    exact hParts.subtype_mk _
  let d₀ : G := ⟨d, hdG⟩
  have hShapeD : shape d₀ = Q := by
    funext a
    apply Subtype.ext
    funext j
    exact hD a j
  let ε := (c - fragmentThreshold (nuclearFragment m ν) Q m.electrons) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hStrict)
  let level (q : G) := fragmentThreshold (nuclearFragment m ν) (shape q) m.electrons
  have hLevel : Continuous level := (fragmentThreshold_continuous (nuclearFragment m ν) m.electrons).comp hShape
  have hSmallOpen : IsOpen {q : G | level q < c - ε} := isOpen_lt hLevel continuous_const
  obtain ⟨V, hV, hSmallEq⟩ := (isOpen_induced_iff (f := (Subtype.val : G → Positions m.nuclei))).mp hSmallOpen
  have hdV : d ∈ V := by
    change d₀ ∈ Subtype.val ⁻¹' V
    rw [hSmallEq]
    change fragmentThreshold (nuclearFragment m ν) (shape d₀) m.electrons < c - ε
    rw [hShapeD]
    dsimp only [ε]
    linarith only [hStrict]
  obtain ⟨δ, hδ, hSmall⟩ := Metric.isOpen_iff.mp (hGOpen.inter hV) d ⟨hdG, hdV⟩
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let P : Set (Positions m.nuclei) := closedBall d r
  let intoG (q : P) : G := ⟨q.val, (hSmall (mem_ball.mpr
    ((mem_closedBall.mp q.property).trans_lt (half_lt_self hδ)))).1⟩
  let shapes (q : P) := shape (intoG q)
  have hShapes : Continuous shapes := hShape.comp (continuous_subtype_val.subtype_mk _)
  have hShapesSmall (q : P) : fragmentThreshold (nuclearFragment m ν) (shapes q) m.electrons < c - ε := by
    change intoG q ∈ {q : G | level q < c - ε}
    rw [← hSmallEq]
    exact (hSmall (mem_ball.mpr ((mem_closedBall.mp q.property).trans_lt (half_lt_self hδ)))).2
  letI : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_closedBall d r)
  obtain ⟨L, hL, hBound⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν m.electrons
    (isCompact_range hShapes) hε
  obtain ⟨B, _, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) (isCompact_range hShapes)
  have hOffsets (q : P) (j : Fin m.nuclei) : ‖q.val j‖ ≤ B := by
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective j
    rw [hIndex]
    exact hRadius (shapes q) (mem_range_self q) a k
  let R := max L (2 * B + 1)
  have hR : 0 < R := hL.trans_le (le_max_left _ _)
  let C : Set (J → Spatial) := {centres | Pairwise fun a b => R ≤ dist (centres a) (centres b)}
  let positions (q : P × C) (j : Fin m.nuclei) := q.1.val j + q.2.val (ν j)
  have hInj (q : P × C) : Function.Injective (positions q) := by
    intro j k hjk
    by_cases hNear : ν j = ν k
    · have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
        rw [nuclearFragmentEmbedding_range]
        rfl
      have hk : k ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
        rw [nuclearFragmentEmbedding_range]
        exact hNear.symm
      obtain ⟨j₁, hj₁⟩ := hj
      obtain ⟨k₁, hk₁⟩ := hk
      have hEqual : q.1.val j = q.1.val k := add_right_cancel (by simpa only [positions, hNear] using hjk)
      have hh : j₁ = k₁ := (intoG q.1).property (ν j) (by
        change q.1.val (nuclearFragmentEmbedding m ν (ν j) j₁) =
          q.1.val (nuclearFragmentEmbedding m ν (ν j) k₁)
        rwa [hj₁, hk₁])
      exact hj₁.symm.trans ((congrArg (nuclearFragmentEmbedding m ν (ν j)) hh).trans hk₁)
    · have hp := q.2.property hNear
      have hTriangle := dist_triangle (q.2.val (ν j)) (positions q j) (q.2.val (ν k))
      have hLeft : dist (q.2.val (ν j)) (positions q j) = ‖q.1.val j‖ := by
        rw [dist_comm, dist_eq_norm]
        simp only [positions, add_sub_cancel_right]
      have hRight : dist (positions q k) (q.2.val (ν k)) = ‖q.1.val k‖ := by
        rw [dist_eq_norm]
        simp only [positions, add_sub_cancel_right]
      rw [← hjk] at hRight
      exact False.elim (by
        linarith only [hp, hTriangle, hLeft, hRight, hOffsets q.1 j, hOffsets q.1 k,
          le_max_right L (2 * B + 1)])
  let layout (q : P × C) : Configuration m := ⟨positions q, hInj q⟩
  have hLayout : Continuous layout := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_apply (ν j)).comp (continuous_subtype_val.comp continuous_snd))
  have hFragment (q : P × C) (a : J) :
      nuclearFragmentConfiguration m (layout q) ν a =
        translate (nuclearFragment m ν a) (q.2.val a) (shapes q.1 a) := by
    apply Subtype.ext
    funext j
    change q.1.val (nuclearFragmentEmbedding m ν a j) +
      q.2.val (ν (nuclearFragmentEmbedding m ν a j)) = q.1.val (nuclearFragmentEmbedding m ν a j) + q.2.val a
    rw [nuclearFragmentEmbedding_label m ν a j]
  have hEnergy (q : P × C) : groundEnergy m (layout q) < c := by
    have h := hBound (shapes q.1) (mem_range_self q.1) (layout q) q.2.val (hFragment q)
      (fun a b hab => (le_max_left L (2 * B + 1)).trans (q.2.property hab))
    rw [fragmentGroundEnergy_neutral] at h
    linarith only [h, hShapesSmall q.1]
  let Small (j : Fin m.nuclei) : Set (OnePoint Spatial) := (fun z : Spatial => (z : OnePoint Spatial)) ''
    ball (d j) r
  let Far : Set (OnePoint Spatial) := ((fun z : Spatial => (z : OnePoint Spatial)) '' closedBall 0 R)ᶜ
  let SmallOpen (j : Fin m.nuclei) : Set (NuclearCompactification m i) :=
    (fun y => y.val (j, (ν j).out)) ⁻¹' Small j
  let FarOpen (a b : J) : Set (NuclearCompactification m i) :=
    if a = b then univ else (fun y => y.val (a.out, b.out)) ⁻¹' Far
  let U := (⋂ j, SmallOpen j) ∩ ⋂ a, ⋂ b, FarOpen a b
  have hFarOpen : IsOpen Far := ((isCompact_closedBall (0 : Spatial) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hU : IsOpen U := by
    refine (isOpen_iInter_of_finite fun j => ?_).inter
      (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
    · exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).preimage
        ((continuous_apply _).comp continuous_subtype_val)
    · by_cases h : a = b
      · simpa only [FarOpen, if_pos h] using (isOpen_univ : IsOpen (univ : Set (NuclearCompactification m i)))
      · simpa only [FarOpen, if_neg h] using hFarOpen.preimage ((continuous_apply _).comp continuous_subtype_val)
  have hxU : x ∈ U := by
    refine ⟨mem_iInter.mpr fun j => ?_, mem_iInter.mpr fun a => mem_iInter.mpr fun b => ?_⟩
    · obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective j
      rw [hIndex]
      change x.val (nuclearFragmentEmbedding m ν a k, (ν (nuclearFragmentEmbedding m ν a k)).out) ∈
        Small (nuclearFragmentEmbedding m ν a k)
      rw [nuclearFragmentEmbedding_label m ν a k, hQ a k]
      exact ⟨(Q a).val k, by rw [hD]; exact mem_ball_self hr, rfl⟩
    · by_cases hab : a = b
      · simp [FarOpen, hab]
      · have hInfty : x.val (a.out, b.out) = OnePoint.infty := by
          by_contra hne
          obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hne
          exact hab ((nuclearClusterLabel_out a).symm.trans
            (((nuclearClusterLabel_eq_iff x).mpr ⟨v, hv.symm⟩).trans (nuclearClusterLabel_out b)))
        simp only [FarOpen, if_neg hab, mem_preimage, hInfty]
        rintro ⟨_, _, h⟩
        exact OnePoint.coe_ne_infty _ h
  have hRecover (y : AnchoredConfiguration m i) (hy : nuclearEmbedding y ∈ U) :
      ∃ q : P × C, y = anchorConfiguration i (layout q) := by
    let centres (a : J) := y.val.val a.out
    let offsets (j : Fin m.nuclei) := y.val.val j - centres (ν j)
    have hP : offsets ∈ P := by
      apply mem_closedBall.mpr
      apply (dist_pi_le_iff hr.le).mpr
      intro j
      obtain ⟨v, hv, hVeq⟩ := mem_iInter.mp hy.1 j
      have hv' : v = offsets j := OnePoint.coe_injective hVeq
      exact (mem_ball.mp (hv' ▸ hv)).le
    have hC : centres ∈ C := by
      intro a b hab
      have hAB := mem_iInter.mp (mem_iInter.mp hy.2 a) b
      simp only [FarOpen, if_neg hab] at hAB
      by_contra! hnot
      apply hAB
      refine ⟨centres a - centres b, ?_, rfl⟩
      simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hnot.le
    refine ⟨(⟨offsets, hP⟩, ⟨centres, hC⟩), ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext j
    change y.val.val j = positions (⟨offsets, hP⟩, ⟨centres, hC⟩) j -
      positions (⟨offsets, hP⟩, ⟨centres, hC⟩) i
    simp only [positions, offsets, sub_add_cancel, y.property, sub_zero]
  refine ⟨U, hU, hxU, fun y z hy hz => ?_⟩
  obtain ⟨p, hp⟩ := hRecover y hy
  obtain ⟨q, hq⟩ := hRecover z hz
  obtain ⟨pShape⟩ : Joined p.1 q.1 := (joinedIn_iff_joined p.1.property q.1.property).mp
    (((convex_closedBall d r).isPathConnected ⟨d, mem_closedBall_self hr.le⟩).joinedIn
      p.1.val p.1.property q.1.val q.1.property)
  obtain ⟨pCentre⟩ : Joined p.2 q.2 := (joinedIn_iff_joined p.2.property q.2.property).mp
    (joinedIn_pairwise_separated_centres hR p.2.property q.2.property)
  let pFull := (pShape.prod pCentre).map ((continuous_anchorConfiguration i).comp hLayout)
  refine ⟨pFull.cast hp hq, fun t => ?_⟩
  change groundEnergy m (anchorConfiguration i (layout ((pShape.prod pCentre) t))).val < c
  rw [groundEnergy_anchorConfiguration]
  exact hEnergy ((pShape.prod pCentre) t)

/-- Subcritical dissociation thresholds verify the boundary splice
hypothesis in the compactification formulation of bounded minimax. -/
theorem exists_coulombSubcriticalBoundaryPatch_image
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hStrict : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons < c) :
    let S := {q : AnchoredConfiguration m i | groundEnergy m q.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro S
  obtain ⟨U, hU, hx, hPatch⟩ := exists_coulombSubcriticalBoundaryPatch x Q hQ hStrict
  refine ⟨U, hU, hx, ?_⟩
  rintro _ ⟨hyU, y, hy, rfl⟩ _ ⟨hzU, z, hz, rfl⟩
  exact ((nuclearEmbedding_isOpenEmbedding m i).isInducing.joinedIn_image hy hz).mpr
    ((hPatch y z hyU hzU).mono (fun w (h : groundEnergy m w.val < c) =>
      show groundEnergy m w.val ≤ c from h.le))

end Isomerization
