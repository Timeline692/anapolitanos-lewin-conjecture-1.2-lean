import Isomerization.ExteriorSuperharmonicDescent

open Filter Set Metric
open scoped Topology

noncomputable section
namespace Isomerization

private theorem eventually_right_lt_of_deriv_nonpos_of_secondDeriv_neg {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hFirst : deriv g 0 ≤ 0)
    (hSecond : deriv (deriv g) 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < g 0 := by
  let d (t : ℝ) := deriv g t - deriv g 0
  have hd : deriv d 0 < 0 := by
    have h := (differentiableAt_of_deriv_ne_zero hSecond.ne).hasDerivAt.sub_const (deriv g 0)
    change HasDerivAt d (deriv (deriv g) 0) 0 at h
    rwa [h.deriv]
  have hSign := eventually_nhdsWithin_sign_eq_of_deriv_neg hd (by simp [d])
  have hNeg : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    filter_upwards [nhdsWithin_le_nhds hSign, self_mem_nhdsWithin] with t ht (hPos : 0 < t)
    have hD : d t < 0 := sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hPos)))
    exact (sub_neg.mp hD).trans_le hFirst
  obtain ⟨δ, hδ, hdNeg⟩ := Metric.mem_nhdsWithin_iff.mp hNeg
  obtain ⟨ε, hε, hCont⟩ := Metric.mem_nhds_iff.mp
    ((hg.eventually (by norm_num)).mono fun _ h => h.continuousAt)
  let c := min δ ε
  have hc : 0 < c := lt_min hδ hε
  refine Metric.mem_nhdsWithin_iff.mpr ⟨c, hc, ?_⟩
  intro t ht
  have htPos : 0 < t := ht.2
  have htNorm : t < c := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos htPos] using ht.1
  have hCT : ContinuousOn g (Icc 0 t) := by
    intro x hx
    have hxBall : x ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_lt (htNorm.trans_le (min_le_right _ _))
    exact (hCont hxBall).continuousWithinAt
  have hStrict : StrictAntiOn g (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCT
    intro x hx
    rw [interior_Icc] at hx
    apply hdNeg
    refine ⟨?_, hx.1⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans (htNorm.trans_le (min_le_left _ _))
  exact hStrict ⟨le_rfl, htPos.le⟩ ⟨htPos.le, le_rfl⟩ htPos

/-- A smooth upper contact with a strictly negative second variation gives a
straight initial segment in the strict sublevel of its entrance energy. -/
theorem exists_unit_initial_descent_of_upperContact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ}
    (hg : ContDiffAt ℝ 2 g (0 : V)) (hContact : g 0 = f 0)
    (hUpper : ∀ᶠ x in 𝓝 (0 : V), f x ≤ g x)
    (v : V) (hv : ‖v‖ = 1) (hNeg : fderiv ℝ (fderiv ℝ g) 0 v v < 0) :
    ∃ w : V, ‖w‖ = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • w) < f 0 := by
  have hRay (w : V) (hW : ‖w‖ = 1) (hFirst : fderiv ℝ g 0 w ≤ 0)
      (hSecond : fderiv ℝ (fderiv ℝ g) 0 w w < 0) :
      ‖w‖ = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • w) < f 0 := by
    refine ⟨hW, ?_⟩
    let line (t : ℝ) := t • w
    let h := g ∘ line
    have hZero : line 0 = 0 := zero_smul ℝ w
    have hLine : ContDiff ℝ 2 line := contDiff_id.smul contDiff_const
    have hgAt : ContDiffAt ℝ 2 g (line 0) := by rwa [hZero]
    have hh : ContDiffAt ℝ 2 h 0 := hgAt.comp 0 hLine.contDiffAt
    have hDeriv : deriv h 0 = fderiv ℝ g 0 w := by
      have hLineD : HasDerivAt line w 0 := by
        simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
      have hgD : HasFDerivAt g (fderiv ℝ g 0) (line 0) := by
        rw [hZero]
        exact (hg.differentiableAt (by norm_num)).hasFDerivAt
      exact (hgD.comp_hasDerivAt 0 hLineD).deriv
    have hhSecond : deriv (deriv h) 0 < 0 := by
      simpa only [zero_add, h, line, Function.comp_apply] using
        (secondDeriv_affineLine hg w).trans_lt hSecond
    have hBelow := eventually_right_lt_of_deriv_nonpos_of_secondDeriv_neg hh (by rwa [hDeriv]) hhSecond
    have hT : Tendsto line (𝓝 0) (𝓝 (0 : V)) := by
      rw [← hZero]
      exact hLine.continuous.continuousAt
    have hLineUpper : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (line t) ≤ g (line t) :=
      nhdsWithin_le_nhds (hT.eventually hUpper)
    filter_upwards [hBelow, hLineUpper] with t hlt hle
    exact hle.trans_lt (by simpa only [h, Function.comp_apply, hZero, hContact] using hlt)
  by_cases hFirst : fderiv ℝ g 0 v ≤ 0
  · exact ⟨v, hRay v hv hFirst hNeg⟩
  · have hFirst' : fderiv ℝ g 0 (-v) ≤ 0 := by
      rw [map_neg, neg_nonpos]
      exact (lt_of_not_ge hFirst).le
    have hNeg' : fderiv ℝ (fderiv ℝ g) 0 (-v) (-v) < 0 := by
      simpa only [map_neg, ContinuousLinearMap.neg_apply, neg_neg] using hNeg
    exact ⟨-v, hRay (-v) (by rwa [norm_neg]) hFirst' hNeg'⟩

end Isomerization
