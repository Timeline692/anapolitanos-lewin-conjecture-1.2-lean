import Isomerization.TranslationDirectionalExit

open Filter Set Metric
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

/-- A pointwise smooth upper support with a uniformly negative trace
forces an exit at any inner radius. The exit is reached in the same
physical strict sublevel and its margin is given by the quadratic
penalty evaluated on the target sphere. -/
theorem exists_quadratic_margin_exit_of_upper_trace
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {ρ R D μ γ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hμ : 0 < μ)
    (hTraceMargin : 2 * μ * (Fintype.card ι : ℝ) < γ)
    (hf : ContinuousOn f (ball 0 R)) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) R,
      ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 g y ∧ g y = f y ∧
        (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        (∑ i, fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ i)) ≤ -γ) :
    ∃ y, ‖y‖ = ρ ∧ f y < D - μ * ρ ^ 2 ∧
      JoinedIn (ball (0 : EuclideanSpace ℝ ι) R ∩ {x | f x < D}) 0 y := by
  let V := EuclideanSpace ℝ ι
  let q (y : V) := μ * ‖y‖ ^ (2 : ℕ)
  let F (y : V) := f y + q y
  let O : Set V := ball 0 R
  let b := EuclideanSpace.basisFun ι ℝ
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hF : ContinuousOn F O := hf.add hq.continuous.continuousOn
  have hF0 : F 0 < D := by simpa [F, q] using hEntry
  have hNoMin (y : V) (hy : y ∈ O) : ¬ IsLocalMin F y := by
    intro hMin
    obtain ⟨g, hg, heq, hAbove, hTrace⟩ := hSupport y hy
    let G (x : V) := g x + q x
    have hMinG : IsLocalMin G y := by
      filter_upwards [hMin, hAbove] with x hLow hUpper
      change g y + q y ≤ g x + q x
      rw [heq]
      exact (show f y + q y ≤ f x + q x from hLow).trans (add_le_add_right hUpper _)
    have hGTrace : 0 ≤ ∑ i, fderiv ℝ (fderiv ℝ G) y (b i) (b i) :=
      Finset.sum_nonneg fun i _ => twice_fderiv_nonneg_of_isLocalMin
        (hg.add hq.contDiffAt) hMinG (b i)
    change 0 ≤ ∑ i, fderiv ℝ (fderiv ℝ (fun x => g x + q x)) y (b i) (b i) at hGTrace
    have hQ (i : ι) : fderiv ℝ (fderiv ℝ q) y (b i) (b i) = 2 * μ := by
      simpa only [q, b.norm_eq_one, one_pow, mul_one] using twice_fderiv_quadraticPenalty μ y (b i)
    simp only [twice_fderiv_add_apply hg hq.contDiffAt, Finset.sum_add_distrib] at hGTrace
    have hQTrace : (∑ i, fderiv ℝ (fderiv ℝ q) y (b i) (b i)) = (Fintype.card ι : ℝ) * (2 * μ) := by
      trans (∑ _i : ι, 2 * μ)
      · exact Finset.sum_congr rfl fun i _ => hQ i
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hQTrace] at hGTrace
    change (∑ i, fderiv ℝ (fderiv ℝ g) y (b i) (b i)) ≤ -γ at hTrace
    linarith only [hTrace, hTraceMargin, hGTrace]
  obtain ⟨y, hY, hJoined⟩ := exists_joinedIn_at_radius_of_noLocalMin hρR hF
    (by simpa only [norm_zero] using hρ) hF0 hNoMin
  have hFY : f y + μ * ‖y‖ ^ 2 < D := hJoined.mem.2.2
  refine ⟨y, hY, ?_, hJoined.mono ?_⟩
  · rw [hY] at hFY
    exact lt_sub_iff_add_lt.mpr hFY
  · intro x hx
    refine ⟨hx.1, ?_⟩
    have hxF : f x + μ * ‖x‖ ^ 2 < D := hx.2
    exact (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg ‖x‖))).trans_lt hxF

/-- On a ball whose radius is proportional to the separation, eighth-order
negative trace supplies a strict sixth-order energy margin on the same
component. This is the quantitative exit required by the neutral cap
construction. -/
theorem exists_sixthOrder_exit_of_upper_trace
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {r ρ D κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hTraceMargin : 2 * κ * (Fintype.card ι : ℝ) < γ)
    (hf : ContinuousOn f (ball 0 (2 * ρ * r))) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r),
      ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 g y ∧ g y = f y ∧
        (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        (∑ i, fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ i)) ≤ -(γ / r ^ (8 : ℕ))) :
    ∃ y, ‖y‖ = ρ * r ∧ f y < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn (ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r) ∩ {x | f x < D}) 0 y := by
  have hSmall : 0 < ρ * r := mul_pos hρ hr
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hSmall]
  have hPenalty : 0 < κ / r ^ (8 : ℕ) := div_pos hκ (pow_pos hr _)
  have hTrace : 2 * (κ / r ^ (8 : ℕ)) * (Fintype.card ι : ℝ) < γ / r ^ (8 : ℕ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right hTraceMargin (pow_pos hr _)
  obtain ⟨y, hy, hGap, hPath⟩ :=
    exists_quadratic_margin_exit_of_upper_trace hSmall hInside hPenalty hTrace hf hEntry hSupport
  refine ⟨y, hy, ?_, hPath⟩
  have hEq : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  rwa [hEq] at hGap

end Isomerization
