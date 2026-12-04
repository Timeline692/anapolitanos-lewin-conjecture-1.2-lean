import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric MeasureTheory
open scoped ContDiff ENNReal

namespace Isomerization

private theorem smooth_close_on_thickening {n : ℕ} {f : Positions n → ℂ}
    (hcont : Continuous f) (hcompact : HasCompactSupport f) {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : Positions n → ℂ, ContDiff ℝ ∞ g ∧
      Function.support g ⊆ cthickening 1 (tsupport f) ∧
      ∀ x, dist (g x) (f x) ≤ τ := by
  let K := cthickening 1 (tsupport f)
  let K' := cthickening 1 K
  have hK : IsCompact K := hcompact.isCompact.cthickening
  have hK' : IsCompact K' := hK.cthickening
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK'.uniformContinuousOn_of_continuous hcont.continuousOn)
      τ hτ
  obtain ⟨g, hgs, hg⟩ := hcont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min zero_lt_one hδ : 0 < min 1 δ)
  have zero_outside (x : Positions n) (hx : x ∉ K) : g x = 0 ∧ f x = 0 := by
    have hf : f x = 0 := by
      by_contra h
      exact hx (self_subset_cthickening _ (subset_tsupport f h))
    have hgdist : dist (g x) (f x) ≤ 0 := by
      apply hg x 0
      intro y hy
      have hfy : f y = 0 := by
        by_contra h
        have hxy : dist x y ≤ 1 := by
          rw [dist_comm]
          exact (lt_min_iff.mp (mem_ball.mp hy)).1.le
        exact hx (mem_cthickening_of_dist_le x y 1 _ (subset_tsupport f h) hxy)
      rw [hf, hfy, dist_self]
    have heq : g x = f x := dist_le_zero.mp hgdist
    exact ⟨heq.trans hf, hf⟩
  refine ⟨g, hgs, ?_, ?_⟩
  · intro x hx
    by_contra hn
    exact hx (zero_outside x hn).1
  · intro x
    by_cases hx : x ∈ K
    · apply hg x τ
      intro y hy
      have hdist := lt_min_iff.mp (mem_ball.mp hy)
      exact (hunif y (mem_cthickening_of_dist_le y x 1 _ hx hdist.1.le)
        x (self_subset_cthickening _ hx) hdist.2).le
    · obtain ⟨hgx, hfx⟩ := zero_outside x hx
      rw [hgx, hfx, dist_self]
      exact hτ.le

private theorem smooth_approx_continuousCompact_L2 {n : ℕ} {f : Positions n → ℂ}
    (hcont : Continuous f) (hcompact : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Positions n → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      MemLp g 2 volume ∧ eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal ε := by
  let K := cthickening 1 (tsupport f)
  have hK : IsCompact K := hcompact.isCompact.cthickening
  let A : ℝ≥0∞ := (volume K) ^ (1 / (2 : ℝ≥0∞).toReal)
  have hA : A ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hK.measure_lt_top.ne).ne
  let τ := ε / (A.toReal + 1)
  have hτ : 0 < τ := by
    dsimp only [τ]
    positivity
  obtain ⟨g, hgs, hgsupp, hgdist⟩ := smooth_close_on_thickening hcont hcompact hτ
  have hgcompact := HasCompactSupport.of_support_subset_isCompact hK hgsupp
  refine ⟨g, hgs, hgcompact, hgs.continuous.memLp_of_hasCompactSupport hgcompact, ?_⟩
  have hmajor (x : Positions n) : ‖(f - g) x‖ ≤ K.indicator (fun _ => τ) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Pi.sub_apply, ← dist_eq_norm, dist_comm]
      exact hgdist x
    · have hgzero : g x = 0 := by
        by_contra h
        exact hx (hgsupp h)
      have hfzero : f x = 0 := by
        by_contra h
        exact hx (self_subset_cthickening _ (subset_tsupport f h))
      simp only [Pi.sub_apply, hfzero, hgzero, sub_zero, norm_zero, indicator_of_notMem hx, le_refl]
  calc
    _ ≤ eLpNorm (K.indicator (fun _ => τ)) 2 volume := eLpNorm_mono_real hmajor
    _ = ENNReal.ofReal (τ * A.toReal) := by
      rw [eLpNorm_indicator_const hK.isClosed.measurableSet (by norm_num) (by norm_num),
        Real.enorm_eq_ofReal hτ.le, ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_toReal hA]
    _ ≤ ENNReal.ofReal ε := by
      apply ENNReal.ofReal_le_ofReal
      have hB : 0 < A.toReal + 1 := by positivity
      have hcalc : τ * (A.toReal + 1) = ε := div_mul_cancel₀ _ hB.ne'
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hτ.le).trans hcalc.le

/-- A square-integrable spin component admits smooth compactly supported
approximations in its L² norm. -/
theorem exists_smoothCompact_approx_L2 {n : ℕ} {f : Positions n → ℂ}
    (hf : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Positions n → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      MemLp g 2 volume ∧ eLpNorm (f - g) 2 volume ≤ ENNReal.ofReal ε := by
  letI : (volume : Measure (Positions n)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hkc, hfk, hcont, hk⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_ne_zero_iff.mpr hε₂)
  obtain ⟨g, hgs, hgc, hg, hkg⟩ := smooth_approx_continuousCompact_L2 hcont hkc hε₂
  refine ⟨g, hgs, hgc, hg, ?_⟩
  calc
    _ = eLpNorm ((f - k) + (k - g)) 2 volume := by rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (f - k) 2 volume + eLpNorm (k - g) 2 volume :=
      eLpNorm_add_le (hf.sub hk).aestronglyMeasurable (hk.sub hg).aestronglyMeasurable (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hfk hkg
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]

/-- Smooth compactly supported representatives are dense in the spatial
L² space of each electronic spin component. -/
theorem dense_smoothCompact_L2 (n : ℕ) :
    Dense {u : Lp ℂ 2 (volume : Measure (Positions n)) |
      ∃ (f : Positions n → ℂ) (hf : MemLp f 2 volume),
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ hf.toLp f = u} := by
  rw [Metric.dense_iff]
  intro u ε hε
  obtain ⟨g, hgs, hgc, hg, hclose⟩ := exists_smoothCompact_approx_L2 (Lp.memLp u) (half_pos hε)
  have hu : edist u (hg.toLp g) ≤ ENNReal.ofReal (ε / 2) := by
    rw [Lp.edist_def]
    exact (eLpNorm_congr_ae ((Filter.EventuallyEq.rfl : (u : Positions n → ℂ) =ᵐ[volume] u).sub
      hg.coeFn_toLp)).le.trans hclose
  refine ⟨hg.toLp g, ⟨?_, ⟨g, hg, hgs, hgc, rfl⟩⟩⟩
  rw [mem_ball, dist_comm, Lp.dist_edist]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

end Isomerization
