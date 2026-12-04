import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Set
open scoped Topology

noncomputable section
namespace Isomerization

/-- A strongly convergent image of bounded Hilbert-space lifts has a lift
with the same norm bound in any closed convex set containing the lifts. -/
theorem exists_bounded_lift_of_tendsto
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set H} (hS : IsClosed S) (hConv : Convex ℝ S) (P : H →L[ℝ] E)
    (z : ℕ → H) (hz : ∀ k, z k ∈ S) {B : ℝ} (hB : ∀ k, ‖z k‖ ≤ B)
    {y : E} (hy : Tendsto (fun k => P (z k)) atTop (𝓝 y)) :
    ∃ x ∈ S, ‖x‖ ≤ B ∧ P x = y := by
  let T (n : ℕ) : Set H := {x | ∃ j ≥ n, z j = x}
  let K (n : ℕ) : Set H := closure (convexHull ℝ (T n))
  have hKin {Q : Set H} (hQ : IsClosed Q) (hQc : Convex ℝ Q) (n : ℕ)
      (hn : ∀ j ≥ n, z j ∈ Q) : K n ⊆ Q :=
    closure_minimal (convexHull_min (fun _ ⟨j, hj, hEq⟩ => hEq ▸ hn j hj) hQc) hQ
  have hKAnti : Antitone K := fun _ _ h =>
    closure_mono (convexHull_mono (fun _ ⟨j, hj, he⟩ => ⟨j, h.trans hj, he⟩))
  have hKNonempty (n : ℕ) : (K n).Nonempty :=
    ⟨z n, subset_closure (subset_convexHull ℝ _ ⟨n, le_rfl, rfl⟩)⟩
  have hKClosed (n : ℕ) : IsClosed (K n) := isClosed_closure
  have hKConv (n : ℕ) : Convex ℝ (K n) := (convex_convexHull ℝ _).closure
  have hKS (n : ℕ) : K n ⊆ S := hKin hS hConv n fun j _ => hz j
  have hKB (n : ℕ) : K n ⊆ Metric.closedBall 0 B :=
    hKin Metric.isClosed_closedBall (convex_closedBall 0 B) n fun j _ => by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hB j
  choose u hu huMin using fun n =>
    exists_norm_eq_iInf_of_complete_convex (hKNonempty n) (hKClosed n).isComplete (hKConv n) 0
  have hMin (n m : ℕ) (h : n ≤ m) : ‖u n‖ ≤ ‖u m‖ := by
    have hb : BddBelow (range fun w : K n => ‖(0 : H) - (w : H)‖) :=
      ⟨0, forall_mem_range.2 fun _ => norm_nonneg _⟩
    have hle := ciInf_le hb (⟨u m, hKAnti h (hu m)⟩ : K n)
    rw [← huMin n] at hle
    simpa only [zero_sub, norm_neg] using hle
  let a (n : ℕ) := ‖u n‖ ^ 2
  have haMono : Monotone a := fun n m h => pow_le_pow_left₀ (norm_nonneg _) (hMin n m h) 2
  have haBdd : BddAbove (range a) := by
    refine ⟨B ^ 2, forall_mem_range.2 fun n => ?_⟩
    have hNu : ‖u n‖ ≤ B := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hKB n (hu n)
    exact pow_le_pow_left₀ (norm_nonneg _) hNu 2
  let L := ⨆ n, a n
  let b (n : ℕ) := √(L - a n)
  have haL (n : ℕ) : a n ≤ L := le_ciSup haBdd n
  have hblim : Tendsto b atTop (𝓝 0) := by
    simpa only [sub_self, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (L - L)).comp (tendsto_const_nhds.sub
        (tendsto_atTop_ciSup haMono haBdd))
  have hDist (n m : ℕ) (hnm : n ≤ m) : dist (u m) (u n) ≤ b n := by
    have hInner := (norm_eq_iInf_iff_real_inner_le_zero (hKConv n) (hu n)).1
      (huMin n) (u m) (hKAnti hnm (hu m))
    rw [zero_sub, inner_neg_left, neg_nonpos] at hInner
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    change ‖u m - u n‖ ^ 2 ≤ √(L - a n) ^ 2
    rw [Real.sq_sqrt (sub_nonneg.mpr (haL n))]
    have hNorm := norm_add_sq_real (u n) (u m - u n)
    rw [add_sub_cancel _ _] at hNorm
    change ‖u m - u n‖ ^ 2 ≤ L - ‖u n‖ ^ 2
    linarith [haL m]
  have hbAnti : Antitone b := fun _ _ h =>
    Real.sqrt_le_sqrt (sub_le_sub_left (haMono h) _)
  have huCauchy : CauchySeq u := cauchySeq_iff_le_tendsto_0.2
    ⟨b, fun _ => Real.sqrt_nonneg _, fun n m N hn hm => by
      rcases le_total n m with h | h
      · rw [dist_comm]
        exact (hDist n m h).trans (hbAnti hn)
      · exact (hDist m n h).trans (hbAnti hm), hblim⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huCauchy
  have hxKin (n : ℕ) : x ∈ K n :=
    (hKClosed n).mem_of_tendsto hx ((eventually_ge_atTop n).mono fun m hm => hKAnti hm (hu m))
  refine ⟨x, hKS 0 (hxKin 0), ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hKB 0 (hxKin 0)
  · apply eq_of_forall_dist_le
    intro ε hε
    have hEventually : ∀ᶠ n in atTop, P (z n) ∈ Metric.ball y ε :=
      hy (Metric.ball_mem_nhds _ hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
    have hTail : K N ⊆ P ⁻¹' Metric.closedBall y ε :=
      hKin (Metric.isClosed_closedBall.preimage P.continuous)
        ((convex_closedBall y ε).linear_preimage P.toLinearMap) N fun j hj =>
          Metric.ball_subset_closedBall (hN j hj)
    exact hTail (hxKin N)

end Isomerization
