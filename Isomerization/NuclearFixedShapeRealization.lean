import Isomerization.NuclearBoundarySublevel
import Isomerization.NuclearReindex
import Isomerization.Translation

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

theorem denseRange_nuclearEmbedding (m : Molecule) (i : Fin m.nuclei) :
    DenseRange (nuclearEmbedding (m := m) (a := i)) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.isInducing.closure_eq_preimage_closure_image]
  change x.val ∈ closure (Subtype.val '' range nuclearEmbedding)
  rw [← Set.range_comp]
  exact x.property

private theorem exists_seq_nuclearEmbedding
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) :
    ∃ Y : ℕ → AnchoredConfiguration m i, Tendsto (fun n => nuclearEmbedding (Y n)) atTop (𝓝 x) := by
  letI := firstCountable_nuclearCompactification m i
  obtain ⟨v, hv, hT⟩ := mem_closure_iff_seq_limit.mp (denseRange_nuclearEmbedding m i x)
  choose Y hY using hv
  refine ⟨Y, ?_⟩
  rw [funext hY]
  exact hT

private theorem nuclearEmbedding_anchor_displacements {m : Molecule} (i : Fin m.nuclei)
    (Y : Configuration m) :
    (nuclearEmbedding (anchorConfiguration i Y)).val = pairDisplacements Y.val := by
  funext p
  change ((Y.val p.1 + -Y.val i - (Y.val p.2 + -Y.val i) : Spatial) : OnePoint Spatial) =
    ↑(Y.val p.1 - Y.val p.2)
  congr 1
  abel

set_option maxHeartbeats 1800000 in
/-- Every collision-free family of cluster shapes read from a nuclear
compactification point can be installed at prescribed sufficiently separated
centers. The resulting anchored layouts converge to the original labelled
point whenever all center separations diverge. -/
theorem exists_fixedClusterShape_layout
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) :
    ∃ R : ℝ, 0 < R ∧
      let Centers := {c : NuclearClusterIndex x → Spatial // Pairwise fun a b => R ≤ dist (c a) (c b)}
      ∃ layout : Centers → Configuration m,
        (∀ c a, (layout c).val a.out = c.val a) ∧
        (∀ c a, nuclearFragmentConfiguration m (layout c) (nuclearClusterLabel x) a =
          translate (nuclearFragment m (nuclearClusterLabel x) a) (c.val a) (Q a)) ∧
        ∀ s : ℕ → Centers,
          (∀ L : ℝ, ∀ᶠ n in atTop, Pairwise fun a b => L ≤ dist ((s n).val a) ((s n).val b)) →
          Tendsto (fun n => nuclearEmbedding (anchorConfiguration i (layout (s n)))) atTop (𝓝 x) := by
  classical
  let ν := nuclearClusterLabel x
  have hFinite (j : Fin m.nuclei) : ∃ d : Spatial, x.val (j, (ν j).out) = ↑d :=
    (nuclearClusterLabel_eq_iff x).mp (nuclearClusterLabel_out (ν j)).symm
  choose d hd using hFinite
  have hOffset (a : NuclearClusterIndex x) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Q a).val j := by
    apply OnePoint.coe_injective
    have h := hd (nuclearFragmentEmbedding m ν a j)
    rw [nuclearFragmentEmbedding_label m ν a j] at h
    exact h.symm.trans (hQ a j)
  have hOffsetInj {a b : Fin m.nuclei} (h : ν a = ν b) (he : d a = d b) : a = b := by
    have ha : a ∈ range (nuclearFragmentEmbedding m ν (ν a)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    have hb : b ∈ range (nuclearFragmentEmbedding m ν (ν a)) := by
      rw [nuclearFragmentEmbedding_range]
      exact h.symm
    obtain ⟨j, hj⟩ := ha
    obtain ⟨k, hk⟩ := hb
    have hEq : (Q (ν a)).val j = (Q (ν a)).val k := by
      rw [← hOffset (ν a) j, ← hOffset (ν a) k, hj, hk, he]
    exact hj.symm.trans ((congrArg (nuclearFragmentEmbedding m ν (ν a)) ((Q (ν a)).property hEq)).trans hk)
  obtain ⟨u, hu⟩ := exists_seq_nuclearEmbedding x
  have hSame {a b : Fin m.nuclei} (h : ν a = ν b) : x.val (a, b) = ↑(d a - d b) := by
    have ha := hd a
    rw [h] at ha
    rw [sub_eq_add_neg]
    exact finite_displacement_trans (nuclearDisplacements_tendsto hu) ha (nuclearDisplacement_swap (hd b))
  let B := ∑ j, ‖d j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => norm_nonneg (d j)
  have hNorm (j : Fin m.nuclei) : ‖d j‖ ≤ B :=
    Finset.single_le_sum (fun k _ => norm_nonneg (d k)) (Finset.mem_univ j)
  let R := 2 * B + 1
  let Centers := {c : NuclearClusterIndex x → Spatial // Pairwise fun a b => R ≤ dist (c a) (c b)}
  let positions (c : Centers) (j : Fin m.nuclei) := c.val (ν j) + d j
  have hDist (c : Centers) (a b : Fin m.nuclei) :
      dist (c.val (ν a)) (c.val (ν b)) ≤ ‖positions c a - positions c b‖ + (‖d a‖ + ‖d b‖) := by
    have hDifference : c.val (ν a) - c.val (ν b) = positions c a - positions c b + (d b - d a) := by
      dsimp only [positions]
      abel
    rw [dist_eq_norm, hDifference]
    exact (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans_eq (add_comm _ _)) _)
  have hInj (c : Centers) : Function.Injective (positions c) := by
    intro a b he
    by_cases hSameClass : ν a = ν b
    · have hOffEq : d a = d b := add_left_cancel (by simpa only [positions, hSameClass] using he)
      exact hOffsetInj hSameClass hOffEq
    · have hSep := c.property hSameClass
      have hNear := hDist c a b
      rw [he, sub_self, norm_zero, zero_add] at hNear
      have hA := hNorm a
      have hB' := hNorm b
      change 2 * B + 1 ≤ _ at hSep
      linarith only [hSep, hNear, hA, hB']
  let layout (c : Centers) : Configuration m := ⟨positions c, hInj c⟩
  refine ⟨R, by dsimp only [R]; positivity, layout, ?_, ?_, ?_⟩
  · intro c a
    have hLabel : ν a.out = a := nuclearClusterLabel_out a
    have hSelf := hd a.out
    rw [hLabel, nuclearDisplacement_diagonal] at hSelf
    have hZero : d a.out = 0 := (OnePoint.coe_injective hSelf).symm
    change c.val (ν a.out) + d a.out = c.val a
    rw [hLabel, hZero, add_zero]
  · intro c a
    apply Subtype.ext
    funext j
    change c.val (ν (nuclearFragmentEmbedding m ν a j)) + d (nuclearFragmentEmbedding m ν a j) =
      (Q a).val j + c.val a
    rw [nuclearFragmentEmbedding_label m ν a j, hOffset a j, add_comm]
  · intro s hSep
    refine Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr ?_
    refine tendsto_pi_nhds.mpr fun ⟨a, b⟩ => ?_
    change Tendsto (fun n => (nuclearEmbedding (anchorConfiguration i (layout (s n)))).val (a, b))
      atTop (𝓝 (x.val (a, b)))
    simp only [nuclearEmbedding_anchor_displacements]
    by_cases hSameClass : ν a = ν b
    · have hFixed (n : ℕ) : pairDisplacements (layout (s n)).val (a, b) = x.val (a, b) := by
        rw [hSame hSameClass]
        change ((positions (s n) a - positions (s n) b : Spatial) : OnePoint Spatial) = ↑(d a - d b)
        congr 1
        dsimp only [positions]
        rw [hSameClass]
        abel
      simpa only [hFixed] using (tendsto_const_nhds (x := x.val (a, b)))
    · have hInfinity : x.val (a, b) = OnePoint.infty := by
        by_contra hne
        obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.mp hne
        exact hSameClass ((nuclearClusterLabel_eq_iff x).mpr ⟨v, hv.symm⟩)
      have hNormEscape : Tendsto (fun n => ‖positions (s n) a - positions (s n) b‖) atTop atTop := by
        refine tendsto_atTop.mpr fun L => ?_
        filter_upwards [hSep (L + (‖d a‖ + ‖d b‖))] with n hn
        have hLower := hn hSameClass
        have hUpper := hDist (s n) a b
        linarith only [hLower, hUpper]
      have hEscapes : Tendsto (fun n => positions (s n) a - positions (s n) b) atTop (coclosedCompact Spatial) := by
        rw [coclosedCompact_eq_cocompact]
        exact tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (by simpa only [dist_zero_right] using hNormEscape)
      rw [hInfinity]
      exact OnePoint.tendsto_coe_infty.comp hEscapes

/-- The representative nuclei of distinct displacement classes separate
along every finite sequence tending to the compactification point. -/
theorem nuclearClusterCenters_diverge_of_displacement_limit
    {m : Molecule} {i : Fin m.nuclei} {x : NuclearCompactification m i}
    {Y : ℕ → AnchoredConfiguration m i}
    (hY : Tendsto (fun n => nuclearEmbedding (Y n)) atTop (𝓝 x)) (L : ℝ) :
    ∀ᶠ n in atTop, Pairwise fun a b : NuclearClusterIndex x => L ≤ dist ((Y n).val.val a.out) ((Y n).val.val b.out) := by
  have hDisp := nuclearDisplacements_tendsto hY
  have hPair (a b : NuclearClusterIndex x) : ∀ᶠ n in atTop, a ≠ b →
      L ≤ dist ((Y n).val.val a.out) ((Y n).val.val b.out) := by
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ hne => (hne hab).elim
    · have hInfinity : x.val (a.out, b.out) = OnePoint.infty := by
        by_contra hne
        obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp hne
        have hLabel := (nuclearClusterLabel_eq_iff x).mpr ⟨d, hd.symm⟩
        exact hab ((nuclearClusterLabel_out a).symm.trans (hLabel.trans (nuclearClusterLabel_out b)))
      have hCo := (tendsto_pi_nhds.mp hDisp) (a.out, b.out)
      rw [hInfinity] at hCo
      have hEscape : Tendsto (fun n => (Y n).val.val a.out - (Y n).val.val b.out) atTop (cocompact Spatial) := by
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.mpr hCo
      have hNorm := tendsto_norm_cocompact_atTop.comp hEscape
      exact (tendsto_atTop.mp hNorm L).mono fun n hn _ => by simpa only [dist_eq_norm] using hn
  exact eventually_all.mpr fun a => eventually_all.mpr fun b => hPair a b

/-- A nuclear compactification point with recovered collision-free shapes
has a finite approximating sequence with those exact shapes at every index. -/
theorem exists_fixedClusterShape_approaching_sequence
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) :
    ∃ (Y : ℕ → Configuration m) (centres : ℕ → NuclearClusterIndex x → Spatial),
      (∀ n a, (Y n).val a.out = centres n a) ∧
      (∀ n a, nuclearFragmentConfiguration m (Y n) (nuclearClusterLabel x) a =
        translate (nuclearFragment m (nuclearClusterLabel x) a) (centres n a) (Q a)) ∧
      (∀ L : ℝ, ∀ᶠ n in atTop, Pairwise fun a b => L ≤ dist (centres n a) (centres n b)) ∧
      Tendsto (fun n => nuclearEmbedding (anchorConfiguration i (Y n))) atTop (𝓝 x) := by
  obtain ⟨R, _, layout, hCentres, hShape, hLimit⟩ := exists_fixedClusterShape_layout x Q hQ
  obtain ⟨u, hu⟩ := exists_seq_nuclearEmbedding x
  let c (k : ℕ) (a : NuclearClusterIndex x) := (u k).val.val a.out
  have hChoose (n : ℕ) : ∃ k, Pairwise fun a b => max R (n : ℝ) ≤ dist (c k a) (c k b) :=
    (nuclearClusterCenters_diverge_of_displacement_limit hu (max R (n : ℝ))).exists
  choose k hk using hChoose
  let s (n : ℕ) : {p : NuclearClusterIndex x → Spatial // Pairwise fun a b => R ≤ dist (p a) (p b)} :=
    ⟨c (k n), fun _ _ hab => (le_max_left R (n : ℝ)).trans (hk n hab)⟩
  have hSep (L : ℝ) : ∀ᶠ n in atTop, Pairwise fun a b => L ≤ dist ((s n).val a) ((s n).val b) := by
    obtain ⟨j, hj⟩ := exists_nat_ge L
    refine (eventually_ge_atTop j).mono fun n hn a b hab => ?_
    have hCompare : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact ((hj.trans hCompare).trans (le_max_right R (n : ℝ))).trans (hk n hab)
  exact ⟨fun n => layout (s n), fun n => (s n).val, fun n => hCentres (s n),
    fun n => hShape (s n), hSep, hLimit s hSep⟩

end Isomerization
