import Isomerization.MultiClusterCriticalShell
import Mathlib.Topology.Baire.Lemmas

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section
namespace Isomerization

private def projectionStretch (e y d : Spatial) : Spatial := d + ⟪e, d⟫_ℝ • y

private def projectionStretchRadius (e : Spatial) : ℝ := (4 * (‖e‖ + 1))⁻¹

private def projectionStretchTube (e : Spatial) : Set Spatial :=
  {y | ∃ t : ℝ, 0 ≤ t ∧ y ∈ Metric.ball (t • e) (projectionStretchRadius e)}

private theorem projectionStretchRadius_pos (e : Spatial) : 0 < projectionStretchRadius e := by
  unfold projectionStretchRadius
  positivity

private theorem projectionStretchTube_open (e : Spatial) : IsOpen (projectionStretchTube e) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨t, ht, hy⟩
  exact mem_of_superset (Metric.isOpen_ball.mem_nhds hy) (fun z hz => ⟨t, ht, hz⟩)

private theorem projectionStretchTube_convex (e : Spatial) : Convex ℝ (projectionStretchTube e) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨t, ht, htx⟩ := hx
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨a * t + b * s, by positivity, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at htx hsy ⊢
  rw [show a • x + b • y - (a * t + b * s) • e = a • (x - t • e) + b • (y - s • e) by
    rw [add_smul, ← smul_smul, ← smul_smul, smul_sub, smul_sub]
    abel]
  let M := max ‖x - t • e‖ ‖y - s • e‖
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc
    _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = M := by rw [← add_mul, hab, one_mul]
    _ < _ := max_lt htx hsy

private theorem projectionStretchTube_ray (e : Spatial) {t : ℝ} (ht : 0 ≤ t) :
    t • e ∈ projectionStretchTube e := ⟨t, ht, Metric.mem_ball_self (projectionStretchRadius_pos e)⟩

private theorem norm_projectionStretch_lower (e d y : Spatial) (hy : y ∈ projectionStretchTube e) :
    (3 / 4 : ℝ) * ‖d‖ ≤ ‖projectionStretch e y d‖ := by
  obtain ⟨t, ht, hty⟩ := hy
  let v := y - t • e
  have hV : ‖v‖ ≤ projectionStretchRadius e := (Metric.mem_ball.mp hty).le
  have hSmall : ‖e‖ * ‖v‖ ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hV (norm_nonneg e)
    have hR : ‖e‖ * projectionStretchRadius e ≤ 1 / 4 := by
      rw [projectionStretchRadius, ← div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity : 0 < 4 * (‖e‖ + 1))).mpr
      linarith
    exact h.trans hR
  have hyEq : t • e + v = y := by dsimp only [v]; abel
  have hLower := norm_projection_stretch_lower e d v ht
  rw [hyEq] at hLower
  exact (mul_le_mul_of_nonneg_right (by linarith only [hSmall]) (norm_nonneg d)).trans hLower

private theorem exists_projection_direction {I : Type*} [Finite I] (d : I → Spatial)
    (hD : ∀ i, d i ≠ 0) : ∃ e : Spatial, ∀ i, ⟪e, d i⟫_ℝ ≠ 0 := by
  have hOpen (i : I) : IsOpen {e : Spatial | ⟪e, d i⟫_ℝ ≠ 0} :=
    isOpen_ne.preimage (show Continuous (fun e : Spatial => ⟪e, d i⟫_ℝ) by fun_prop)
  have hDense (i : I) : Dense {e : Spatial | ⟪e, d i⟫_ℝ ≠ 0} := by
    let K := LinearMap.ker ((innerSL ℝ (d i)).toLinearMap)
    have hInt : interior (K : Set Spatial) = ∅ := by
      by_contra h
      have hTop := K.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h)
      have hd : d i ∈ K := hTop ▸ Submodule.mem_top
      change ⟪d i, d i⟫_ℝ = 0 at hd
      exact hD i (inner_self_eq_zero.mp hd)
    have hEq : {e : Spatial | ⟪e, d i⟫_ℝ ≠ 0} = (K : Set Spatial)ᶜ := by
      ext e
      change ⟪e, d i⟫_ℝ ≠ 0 ↔ ⟪d i, e⟫_ℝ ≠ 0
      rw [real_inner_comm]
    rw [hEq]
    rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, compl_compl, hInt, compl_empty]
  obtain ⟨e, he⟩ := (dense_iInter_of_isOpen hOpen hDense).nonempty
  exact ⟨e, fun i => mem_iInter.mp he i⟩

private theorem tendsto_projectionStretch_ray_cocompact (e d : Spatial) (h : ⟪e, d⟫_ℝ ≠ 0) :
    Tendsto (fun t : ℝ => projectionStretch e (t • e) d) atTop (cocompact Spatial) := by
  have he : e ≠ 0 := by rintro rfl; simp at h
  rw [← comap_dist_left_atTop_eq_cocompact (0 : Spatial)]
  apply tendsto_comap_iff.mpr
  apply tendsto_atTop.mpr
  intro B
  let D := |⟪e, d⟫_ℝ| * ‖e‖
  have hD : 0 < D := mul_pos (abs_pos.mpr h) (norm_pos_iff.mpr he)
  filter_upwards [eventually_ge_atTop (max 0 ((B + ‖d‖) / D))] with t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hB : B + ‖d‖ ≤ t * D := (div_le_iff₀ hD).mp ((le_max_right _ _).trans ht)
  have hTriangle := norm_sub_le ((projectionStretch e (t • e) d)) d
  rw [show projectionStretch e (t • e) d - d = (t * ⟪e, d⟫_ℝ) • e by
    simp only [projectionStretch, smul_smul, mul_comm]; abel,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, mul_assoc] at hTriangle
  change t * D ≤ ‖projectionStretch e (t • e) d‖ + ‖d‖ at hTriangle
  rw [Function.comp_apply, dist_zero_left]
  linarith only [hB, hTriangle]

private theorem tendstoUniformlyOn_projectionStretch_finite {F : Spatial → ℝ} (e : Spatial)
    {R : ℝ} (hR : 0 < R) (hF : ContinuousOn F {x | R < ‖x‖}) {K : Set Spatial}
    (hK : IsCompact K) (hKTube : K ⊆ projectionStretchTube e)
    {d : ℕ → Spatial} {v : Spatial} (hD : Tendsto d atTop (𝓝 v)) (hFar : ∀ n, 2 * R ≤ ‖d n‖) :
    TendstoUniformlyOn (fun n y => F (projectionStretch e y (d n)))
      (fun y => F (projectionStretch e y v)) atTop K := by
  let T := insert v (range d)
  have hT : IsCompact T := hD.isCompact_insert_range
  have hV : 2 * R ≤ ‖v‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hD.norm hFar
  have hTV (z : Spatial) (hz : z ∈ T) : 2 * R ≤ ‖z‖ := by
    rcases hz with rfl | ⟨n, rfl⟩
    · exact hV
    · exact hFar n
  let G (p : Spatial × Spatial) := projectionStretch e p.2 p.1
  have hG : Continuous G := by dsimp only [G, projectionStretch]; fun_prop
  have hImage : MapsTo G (T ×ˢ K) {x | R < ‖x‖} := by
    intro p hp
    have h := norm_projectionStretch_lower e p.1 p.2 (hKTube hp.2)
    change R < ‖projectionStretch e p.2 p.1‖
    linarith only [h, hTV p.1 hp.1, hR]
  have hU := (hT.prod hK).uniformContinuousOn_of_continuous (hF.comp hG.continuousOn hImage)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hClose⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  filter_upwards [hD.eventually (Metric.ball_mem_nhds v hδ)] with n hn y hy
  rw [dist_comm]
  exact hClose (d n, y) ⟨mem_insert_of_mem _ (mem_range_self n), hy⟩
    (v, y) ⟨mem_insert _ _, hy⟩ (by simpa [Prod.dist_eq] using hn)

private theorem tendstoUniformlyOn_projectionStretch_escape {F : Spatial → ℝ} (e : Spatial)
    (hF : Tendsto F (cocompact Spatial) (𝓝 0)) {K : Set Spatial} (hKTube : K ⊆ projectionStretchTube e)
    {d : ℕ → Spatial} (hD : Tendsto d atTop (cocompact Spatial)) :
    TendstoUniformlyOn (fun n y => F (projectionStretch e y (d n))) (fun _ => 0) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hEventually := hF.eventually (Metric.ball_mem_nhds 0 hε)
  rw [← comap_dist_left_atTop_eq_cocompact (0 : Spatial)] at hEventually
  obtain ⟨T, hT, hSub⟩ := hEventually
  obtain ⟨B, hB⟩ := eventually_atTop.mp hT
  have hNorm := tendsto_norm_cocompact_atTop.comp hD
  filter_upwards [tendsto_atTop.mp hNorm (4 * B / 3)] with n hn y hy
  simp only [Function.comp_apply] at hn
  have hLow := norm_projectionStretch_lower e (d n) y (hKTube hy)
  have hLarge : dist 0 (projectionStretch e y (d n)) ∈ T := by
    apply hB
    rw [dist_zero_left]
    linarith only [hLow, hn]
  rw [dist_comm]
  exact hSub hLarge

private def criticalShellPairs (A : Type*) [Fintype A] : Finset (A × A) := by
  classical
  exact Finset.univ.filter fun p => p.1 ≠ p.2

open private spatialLaplacian_eq_trace from Isomerization.MultiClusterCriticalShell in
private theorem harmonicAt_spatial_zero (y : Spatial) :
    InnerProductSpace.HarmonicAt (fun _ : Spatial => (0 : ℝ)) y := by
  refine ⟨contDiffAt_const, Eventually.of_forall fun z => ?_⟩
  rw [spatialLaplacian_eq_trace]
  simp [spatialHessianMatrix, Matrix.trace, Matrix.diag]

set_option maxHeartbeats 6500000 in
/-- A negative strict sublevel component of a frozen finite sum of decaying
harmonic pair kernels reaches the inner separation shell. The proof allows
unbounded centre diameter and includes escaping proper subclusters. -/
theorem exists_joinedIn_pairKernel_shell {A : Type*} [Fintype A] (F : A × A → Spatial → ℝ)
    {R θ : ℝ} (hR : 0 < R) (hθ : θ < 0)
    (hH : ∀ p : A × A, p.1 ≠ p.2 → InnerProductSpace.HarmonicOnNhd (F p) {d | R < ‖d‖})
    (hDecay : ∀ p : A × A, p.1 ≠ p.2 → Tendsto (F p) (cocompact Spatial) (𝓝 0))
    (hBound : ∃ M : ℝ, ∀ p : A × A, p.1 ≠ p.2 → ∀ d, 2 * R ≤ ‖d‖ → M ≤ F p d)
    (x : A → Spatial) :
    let P := criticalShellPairs A
    let E (c : A → Spatial) := ∑ p ∈ P, F p (c p.2 - c p.1)
    let G := {c : A → Spatial | ∀ i j, i ≠ j → R < ‖c j - c i‖}
    let U := G ∩ {c | E c < θ}
    x ∈ U → ∃ y, JoinedIn U x y ∧ ∃ i j, i ≠ j ∧ ‖y j - y i‖ ≤ 2 * R := by
  classical
  intro P E G U hx
  let C := pathComponentIn U x
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  by_contra hNo
  have hFar (c : A → Spatial) (hc : c ∈ C) (p : A × A) (hp : p.1 ≠ p.2) :
      2 * R ≤ ‖c p.2 - c p.1‖ :=
    (lt_of_not_ge fun h => hNo ⟨c, hc, p.1, p.2, hp, h⟩).le
  have hPairs (p : A × A) (hp : p ∈ P) : p.1 ≠ p.2 := by
    simpa only [P, criticalShellPairs, Finset.mem_filter, Finset.mem_univ, true_and] using hp
  obtain ⟨M, hM⟩ := hBound
  have hLower : BddBelow (E '' C) := by
    refine ⟨∑ _ ∈ P, M, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact Finset.sum_le_sum fun p hp => hM p (hPairs p hp) _ (hFar c hc p (hPairs p hp))
  let s := sInf (E '' C)
  have hLow (c) (hc : c ∈ C) : s ≤ E c := csInf_le hLower (mem_image_of_mem E hc)
  have hsθ : s < θ := (hLow x hxC).trans_lt hx.2
  obtain ⟨seq, _, hSeq, hSeqC⟩ := exists_seq_tendsto_sInf (show (E '' C).Nonempty from ⟨_, x, hxC, rfl⟩) hLower
  choose c hc hEq using hSeqC
  obtain ⟨φ, d, hφ, hLimits⟩ := exists_subsequence_labelledCentreDisplacement_limit c
  have hValue : Tendsto (fun n => E (c (φ n))) atTop (𝓝 s) := by
    simpa only [hEq, Function.comp_apply] using hSeq.comp hφ.tendsto_atTop
  let FinitePair (p : A × A) := ∃ v : Spatial, d p = ↑v
  let v (p : A × A) : Spatial := if h : FinitePair p then h.choose else 0
  have hFinite (p : A × A) (h : FinitePair p) :
      Tendsto (fun n => c (φ n) p.2 - c (φ n) p.1) atTop (𝓝 (v p)) := by
    have hv : d p = ↑(v p) := by
      dsimp only [v]
      rw [dif_pos h]
      exact h.choose_spec
    exact (hLimits p.1 p.2).1 (v p) hv
  have hEscape (p : A × A) (h : ¬ FinitePair p) :
      Tendsto (fun n => c (φ n) p.2 - c (φ n) p.1) atTop (cocompact Spatial) := by
    apply (hLimits p.1 p.2).2
    by_contra hn
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hn
    exact h ⟨w, hw.symm⟩
  have hvFar (p : A × A) (hp : p ∈ P) (h : FinitePair p) : 2 * R ≤ ‖v p‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hFinite p h).norm
      (fun n => hFar (c (φ n)) (hc _) p (hPairs p hp))
  let I := {p : A × A // p ∈ P ∧ FinitePair p}
  obtain ⟨e, he⟩ := exists_projection_direction (fun p : I => v p.val) (fun p =>
    norm_ne_zero_iff.mp ((by positivity : 0 < 2 * R).trans_le (hvFar p.val p.property.1 p.property.2)).ne')
  let Ω := projectionStretchTube e
  have h0 : (0 : Spatial) ∈ Ω := by simpa only [zero_smul] using projectionStretchTube_ray e (t := 0) le_rfl
  let Γ (n : ℕ) (y : Spatial) := stretchLabelledCentres e y (c (φ n))
  have hΓ0 (n : ℕ) : Γ n 0 = c (φ n) := funext fun _ => by simp [Γ, stretchLabelledCentres]
  have hΓ (n : ℕ) : Continuous (Γ n) := by
    apply continuous_pi
    intro a
    change Continuous (fun y : Spatial => c (φ n) a + ⟪e, c (φ n) a⟫_ℝ • y)
    exact continuous_const.add (continuous_id.const_smul _)
  let fTerm (p : A × A) (y : Spatial) := if FinitePair p then F p (projectionStretch e y (v p)) else 0
  let f (y : Spatial) := ∑ p ∈ P, fTerm p y
  have hHarmonic : InnerProductSpace.HarmonicOnNhd f Ω := by
    intro y hy
    have hTerm (p : A × A) (hp : p ∈ P) : InnerProductSpace.HarmonicAt (fTerm p) y := by
      by_cases h : FinitePair p
      · simp only [fTerm, if_pos h, projectionStretch]
        apply harmonicAt_spatial_affine_scale
        apply hH p (hPairs p hp)
        have hb := norm_projectionStretch_lower e (v p) y hy
        change R < ‖projectionStretch e y (v p)‖
        linarith only [hb, hvFar p hp h, hR]
      · simp only [fTerm, if_neg h]
        exact harmonicAt_spatial_zero y
    have hSum (S : Finset (A × A)) (hS : S ⊆ P) :
        InnerProductSpace.HarmonicAt (fun y => ∑ p ∈ S, fTerm p y) y := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using harmonicAt_spatial_zero y
      | insert p S hp ih =>
          simpa only [Finset.sum_insert hp, Pi.add_apply] using
            (hTerm p (hS (Finset.mem_insert_self _ _))).add (ih (Finset.subset_insert _ _ |>.trans hS))
    exact hSum P Subset.rfl
  have hUniform (K : Set Spatial) (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n => E ∘ Γ n) f atTop K := by
    let g (p : A × A) (n : ℕ) (y : Spatial) := F p (Γ n y p.2 - Γ n y p.1)
    have hTerm (p : A × A) (hp : p ∈ P) : TendstoUniformlyOn (g p) (fTerm p) atTop K := by
      by_cases h : FinitePair p
      · simpa only [g, Γ, stretchLabelledCentres_sub, fTerm, if_pos h, projectionStretch] using
          tendstoUniformlyOn_projectionStretch_finite e hR
            (fun z hz => (hH p (hPairs p hp) z hz).1.continuousAt.continuousWithinAt) hK hKΩ
            (hFinite p h) (fun n => hFar (c (φ n)) (hc _) p (hPairs p hp))
      · simpa only [g, Γ, stretchLabelledCentres_sub, fTerm, if_neg h, projectionStretch] using
          tendstoUniformlyOn_projectionStretch_escape e (hDecay p (hPairs p hp)) hKΩ (hEscape p h)
    have hSum (S : Finset (A × A)) (hS : S ⊆ P) : TendstoUniformlyOn
        (fun n y => ∑ p ∈ S, g p n y) (fun y => ∑ p ∈ S, fTerm p y) atTop K := by
      induction S using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using
          (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))).tendstoUniformlyOn_const (s := K)
      | insert p S hp ih =>
          simpa only [Finset.sum_insert hp, Pi.add_apply] using
            (hTerm p (hS (Finset.mem_insert_self _ _))).add (ih (Finset.subset_insert _ _ |>.trans hS))
    exact hSum P Subset.rfl
  have h0Value : f 0 = s := by
    have h := (hUniform {0} (singleton_subset_iff.mpr h0) isCompact_singleton).tendsto_at (mem_singleton 0)
    have h' : Tendsto (fun n => E (c (φ n))) atTop (𝓝 (f 0)) := by
      simpa only [Function.comp_apply, hΓ0] using h
    exact tendsto_nhds_unique h' hValue
  have hGeom (n : ℕ) (y : Spatial) (hy : y ∈ Ω) : Γ n y ∈ G := by
    intro i j hij
    change R < ‖stretchLabelledCentres e y (c (φ n)) j - stretchLabelledCentres e y (c (φ n)) i‖
    rw [stretchLabelledCentres_sub]
    have h := norm_projectionStretch_lower e (c (φ n) j - c (φ n) i) y hy
    exact lt_of_lt_of_le (by linarith only [hFar (c (φ n)) (hc _) (i, j) hij, hR]) h
  have hConst := eqOn_const_of_harmonic_limit_of_component_lowerBound E G x
    (projectionStretchTube_open e) (projectionStretchTube_convex e).isPreconnected h0 f hHarmonic h0Value hsθ
    Γ (fun n => (hΓ n).continuousOn)
    (fun n => by rw [hΓ0]; exact hc (φ n))
    hLow (fun K hKΩ _ => Eventually.of_forall fun n _ hy => hGeom n _ (hKΩ hy)) hUniform
  have hDecayF : Tendsto (fun t : ℝ => f (t • e)) atTop (𝓝 0) := by
    have hTerm (p : A × A) (hp : p ∈ P) : Tendsto (fun t : ℝ => fTerm p (t • e)) atTop (𝓝 0) := by
      by_cases h : FinitePair p
      · simp only [fTerm, if_pos h]
        exact (hDecay p (hPairs p hp)).comp (tendsto_projectionStretch_ray_cocompact e (v p) (he ⟨p, hp, h⟩))
      · simp only [fTerm, if_neg h]
        exact tendsto_const_nhds
    simpa only [f, Finset.sum_const_zero] using tendsto_finset_sum P hTerm
  have hConstLim : Tendsto (fun t : ℝ => f (t • e)) atTop (𝓝 s) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (hConst (projectionStretchTube_ray e ht)).symm)
  exact (ne_of_lt (hsθ.trans hθ)) (tendsto_nhds_unique hConstLim hDecayF)

end Isomerization
