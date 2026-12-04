import Isomerization.PhysicalOverlapMassBound
import Isomerization.BallPartition
import Mathlib.Analysis.Calculus.MeanValue

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff NNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The product cutoff for a fixed assignment of electron labels to centres.
Each factor is one on the inner ball and zero beyond the outer ball. -/
def labelledPhysicalOverlapCutoff (L : ℝ) (c : Positions n) (x : Positions n) : ℝ :=
  ∏ i, ballPartition L (c i) false (x i)

theorem contDiff_labelledPhysicalOverlapCutoff (L : ℝ) (c : Positions n) :
    ContDiff ℝ ∞ (labelledPhysicalOverlapCutoff L c) :=
  contDiff_prod fun i _ => (ballPartition_smooth L (c i) false).comp (contDiff_apply ℝ Spatial i)

theorem labelledPhysicalOverlapCutoff_unit_interval (L : ℝ) (c x : Positions n) :
    0 ≤ labelledPhysicalOverlapCutoff L c x ∧ labelledPhysicalOverlapCutoff L c x ≤ 1 := by
  have hNonneg (i : Fin n) : 0 ≤ ballPartition L (c i) false (x i) := ballPartition_nonneg L (c i) false (x i)
  refine ⟨Finset.prod_nonneg fun i _ => hNonneg i, Finset.prod_le_one (fun i _ => hNonneg i) ?_⟩
  intro i _
  have h := ballPartition_square_sum L (c i) (x i)
  rw [Fintype.sum_bool] at h
  nlinarith only [h, sq_nonneg (ballPartition L (c i) true (x i)), hNonneg i]

theorem labelledPhysicalOverlapCutoff_eq_one_of_mem_closedBall {L : ℝ} (hL : 0 < L)
    (c x : Positions n) (hx : x ∈ closedBall c L) : labelledPhysicalOverlapCutoff L c x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact (ballPartition_on_inner hL ((dist_pi_le_iff hL.le).1 (mem_closedBall.mp hx) i)).1

theorem hasCompactSupport_labelledPhysicalOverlapCutoff {L : ℝ} (hL : 0 < L) (c : Positions n) :
    HasCompactSupport (labelledPhysicalOverlapCutoff L c) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (2 * L)) ?_
  intro x hx
  apply mem_closedBall.mpr
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2 * L)).2
  intro i
  have hi : ballPartition L (c i) false (x i) ≠ 0 := fun h =>
    hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  exact (mem_ball.mp (ballPartition_inside_support hL (c i) hi)).le

/-- At fixed cutoff radius the Lipschitz constant is independent of the
assignment and all fragment-centre coordinates. -/
theorem exists_labelledPhysicalOverlapCutoff_uniform_lipschitz {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ≥0, ∀ c : Positions n, LipschitzWith B (labelledPhysicalOverlapCutoff L c) := by
  let g := labelledPhysicalOverlapCutoff L (0 : Positions n)
  have hg : ContDiff ℝ ∞ g := contDiff_labelledPhysicalOverlapCutoff L 0
  have hgc : HasCompactSupport g := hasCompactSupport_labelledPhysicalOverlapCutoff hL 0
  obtain ⟨D, hD⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  let B : ℝ≥0 := ⟨D, (norm_nonneg _).trans (hD 0)⟩
  have hLip : LipschitzWith B g := lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp))
    (fun x => by exact_mod_cast hD x)
  refine ⟨B, fun c => ?_⟩
  have hTrans : LipschitzWith 1 (fun x : Positions n => x - c) :=
    LipschitzWith.of_dist_le_mul fun x y => by simp only [dist_sub_right, NNReal.coe_one, one_mul, le_rfl]
  have hEq : labelledPhysicalOverlapCutoff L c = g ∘ (fun x => x - c) := by
    funext x
    change (∏ i : Fin n, ballPartition L (c i) false (x i)) = ∏ i : Fin n, ballPartition L 0 false (x i - c i)
    exact Finset.prod_congr rfl fun i _ => by simp only [ballPartition, Function.comp_apply, sub_zero]
  rw [hEq]
  simpa only [mul_one] using hLip.comp hTrans

private theorem integral_labelledPhysicalOverlapCutoff_sq_ge (u : sobolevGraphClosure n)
    {L : ℝ} (hL : 0 < L) (c : Positions n) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    (∫ x in closedBall c L, b x ^ 2) ≤ ∫ x, (labelledPhysicalOverlapCutoff L c x * b x) ^ 2 := by
  intro b
  have hbM : Measurable b := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun s _ => (Lp.stronglyMeasurable (u.val (s, none))).measurable.norm.pow_const 2
  have hbI : Integrable (fun x => b x ^ 2) := by
    simp only [b, spinMassAmplitude, spinMassDensity, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact integrable_finset_sum _ fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))
  have haI : Integrable (fun x => (labelledPhysicalOverlapCutoff L c x * b x) ^ 2) := by
    refine hbI.mono' (((contDiff_labelledPhysicalOverlapCutoff L c).continuous.measurable.mul hbM).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    obtain ⟨h₀, h₁⟩ := labelledPhysicalOverlapCutoff_unit_interval L c x
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2)
  calc
    _ = ∫ x in closedBall c L, (labelledPhysicalOverlapCutoff L c x * b x) ^ 2 := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      change b x ^ 2 = (labelledPhysicalOverlapCutoff L c x * b x) ^ 2
      rw [labelledPhysicalOverlapCutoff_eq_one_of_mem_closedBall hL c x hx, one_mul]
    _ ≤ _ := setIntegral_le_integral haI (Eventually.of_forall fun _ => sq_nonneg _)

/-- Positive labelled-ball mass yields at least half that mass for the actual
finite overlap when the displacements satisfy the explicit translation budget. -/
theorem exists_labelledPhysicalOverlap_sq_integral_ge_half {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ≥0, ∀ (u : sobolevGraphClosure n) (c : Positions n) (T : Finset (Positions n)) (hT : 0 ∈ T) (p : ℝ),
      let b := spinMassAmplitude (fun s x => u.val (s, none) x)
      let a := fun x => labelledPhysicalOverlapCutoff L c x * b x
      let K := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * ‖u‖
      closedMass u ≤ 1 → p ≤ (∫ x in closedBall c L, b x ^ 2) →
      4 * (K + 1) * (∑ s ∈ T, ‖s‖) ≤ p →
      p / 2 ≤ ∫ x, finiteTranslateOverlap T ⟨0, hT⟩ a x ^ 2 := by
  obtain ⟨B, hB⟩ := exists_labelledPhysicalOverlapCutoff_uniform_lipschitz (n := n) hL
  refine ⟨B, fun u c T hT p => ?_⟩
  intro b a K hNorm hMass hBudget
  exact physicalOverlap_sq_integral_ge_half_of_closedGraph u (labelledPhysicalOverlapCutoff L c) (hB c)
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L c x).1)
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L c x).2)
    hNorm T hT p (hMass.trans (integral_labelledPhysicalOverlapCutoff_sq_ge u hL c)) hBudget

end Isomerization
