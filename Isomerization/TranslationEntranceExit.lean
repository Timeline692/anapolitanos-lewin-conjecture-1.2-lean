import Isomerization.TranslationDirectionalExit
import Isomerization.TranslationEntranceDescent
import Isomerization.TranslationFirstSphere

open Filter Set Metric
open scoped Topology

noncomputable section
namespace Isomerization

/-- A pointwise upper support with uniformly negative curvature gives a path
that descends strictly from its entrance energy and stops on the target sphere. -/
theorem exists_path_from_entrance_of_upper_direction
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {ρ R μ γ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hμ : 0 < μ) (hMargin : 2 * μ < γ)
    (hf : ContinuousOn f (ball 0 R))
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) R,
      ∃ g : EuclideanSpace ℝ ι → ℝ, ∃ u : EuclideanSpace ℝ ι,
        ContDiffAt ℝ 2 g y ∧ g y = f y ∧ (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ g) y u u ≤ -γ) :
    ∃ y, ‖y‖ = ρ ∧ f y < f 0 - μ * ρ ^ 2 ∧ ∃ path : Path 0 y,
      (∀ t, ‖path t‖ ≤ ρ) ∧ ∀ t : unitInterval, 0 < (t : ℝ) → f (path t) < f 0 := by
  let V := EuclideanSpace ℝ ι
  let q (y : V) := μ * ‖y‖ ^ (2 : ℕ)
  let F (y : V) := f y + q y
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hF : ContinuousOn F (ball 0 R) := hf.add hq.continuous.continuousOn
  have hF0 : F 0 = f 0 := by simp [F, q]
  have hPenalized (y : V) (hy : y ∈ ball 0 R) :
      ∃ g : V → ℝ, ∃ u : V, ContDiffAt ℝ 2 g y ∧ g y = F y ∧
        (∀ᶠ x in 𝓝 y, F x ≤ g x) ∧ ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ g) y u u < 0 := by
    obtain ⟨g, u, hg, hEq, hAbove, hu, hNeg⟩ := hSupport y hy
    refine ⟨fun x => g x + q x, u, hg.add hq.contDiffAt,
      congrArg (fun t => t + q y) hEq, ?_, hu, ?_⟩
    · exact hAbove.mono fun x hx => add_le_add_right hx (q x)
    · rw [twice_fderiv_add_apply hg hq.contDiffAt, twice_fderiv_quadraticPenalty μ y u,
        hu, one_pow, mul_one]
      linarith only [hNeg, hMargin]
  have hNoMin (y : V) (hy : y ∈ ball 0 R) : ¬ IsLocalMin F y := by
    intro hMin
    obtain ⟨g, u, hg, hEq, hAbove, _, hNeg⟩ := hPenalized y hy
    have hMinG : IsLocalMin g y := by
      filter_upwards [hMin, hAbove] with x hLow hUp
      exact hEq ▸ hLow.trans hUp
    exact hNeg.not_ge (twice_fderiv_nonneg_of_isLocalMin hg hMinG u)
  obtain ⟨g, u, hg, hEq, hUpper, hu, hNeg⟩ := hPenalized 0 (mem_ball_self (hρ.trans hρR))
  obtain ⟨w, hw, hBelow⟩ := exists_unit_initial_descent_of_upperContact hg hEq hUpper u hu hNeg
  obtain ⟨δ, hδ, hBelowδ⟩ := Metric.mem_nhdsWithin_iff.mp hBelow
  let τ := min δ ρ / 2
  have hτ : 0 < τ := half_pos (lt_min hδ hρ)
  have hτδ : τ < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hτρ : τ < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  let z : V := τ • w
  have hzNorm : ‖z‖ = τ := by
    simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos hτ, hw, mul_one]
  have hzR : z ∈ ball (0 : V) R := by
    rw [mem_ball, dist_zero_right, hzNorm]
    exact hτρ.trans hρR
  have hRay (s : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) : F (s • w) < F 0 := by
    apply hBelowδ
    refine ⟨?_, hs⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hsτ.trans_lt hτδ
  obtain ⟨b, hb, path, hPath⟩ :=
    exists_joinedIn_outside_radius_of_noLocalMin hρR hF hzR (hRay τ hτ le_rfl) hNoMin
  obtain ⟨y, hy, stopped, hStopped, hRange, _⟩ :=
    path_truncate_at_first_sphere path (hzNorm.trans_lt hτρ) hb.le
  have hStoppedLow (t) : F (stopped t) < F 0 := by
    obtain ⟨s, hs⟩ := hRange (mem_range_self t)
    rw [← hs]
    exact (hPath s).2
  have hyLow : f y + μ * ρ ^ 2 < f 0 := by
    have h := hStoppedLow 1
    rw [stopped.target, hF0] at h
    change f y + μ * ‖y‖ ^ 2 < f 0 at h
    rwa [hy] at h
  let first : Path (0 : V) z :=
    { toFun := fun t => (t : ℝ) • z
      continuous_toFun := continuous_subtype_val.smul continuous_const
      source' := by simp
      target' := by simp }
  have hFirstNorm (t) : ‖first t‖ ≤ ρ := by
    change ‖(t : ℝ) • z‖ ≤ ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, hzNorm]
    exact (mul_le_of_le_one_left hτ.le t.property.2).trans hτρ.le
  have hFirstLow (t : unitInterval) (ht : 0 < (t : ℝ)) : F (first t) < F 0 := by
    change F ((t : ℝ) • (τ • w)) < F 0
    rw [smul_smul]
    exact hRay _ (mul_pos ht hτ) (mul_le_of_le_one_left hτ.le t.property.2)
  refine ⟨y, hy, lt_sub_iff_add_lt.mpr hyLow, first.trans stopped, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hFirstNorm _
    · exact hStopped _
  · intro t ht
    have hLow : F ((first.trans stopped) t) < F 0 := by
      rw [Path.trans_apply]
      split_ifs
      · exact hFirstLow _ (mul_pos zero_lt_two ht)
      · exact hStoppedLow _
    rw [hF0] at hLow
    exact (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg _))).trans_lt hLow

end Isomerization
