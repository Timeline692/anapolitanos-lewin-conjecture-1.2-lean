import Isomerization.GroundFragmentTranslationExit

open Filter Set Metric
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

private theorem secondDeriv_eq_twice_fderiv_at_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ g) 0 1 1 := by
  simpa only [smul_eq_mul, mul_one, zero_add] using secondDeriv_affineLine hg (1 : ℝ)

/-- At each point a one-dimensional upper support with enough negative
curvature suffices for the same quadratic-margin exit. -/
theorem exists_quadratic_margin_exit_of_upper_line
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] {f : V → ℝ}
    {ρ R D μ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hμ : 0 < μ)
    (hf : ContinuousOn f (ball 0 R)) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : V) R,
      ∃ u : V, ∃ g : ℝ → ℝ, ‖u‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧ g 0 = f y ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • u) ≤ g t) ∧ deriv (deriv g) 0 < -(2 * μ)) :
    ∃ y, ‖y‖ = ρ ∧ f y < D - μ * ρ ^ 2 ∧
      JoinedIn (ball (0 : V) R ∩ {x | f x < D}) 0 y := by
  let q (x : V) := μ * ‖x‖ ^ 2
  let F (x : V) := f x + q x
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hF : ContinuousOn F (ball 0 R) := hf.add hq.continuous.continuousOn
  have hF0 : F 0 < D := by simpa [F, q] using hEntry
  have hNoMin (y : V) (hy : y ∈ ball (0 : V) R) : ¬ IsLocalMin F y := by
    intro hMin
    obtain ⟨u, g, hu, hg, hEq, hAbove, hNeg⟩ := hSupport y hy
    let line (t : ℝ) := y + t • u
    let p (t : ℝ) := q (line t)
    have hLine : ContDiff ℝ 2 line := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hLine0 : line 0 = y := by simp [line]
    have hNear : Tendsto line (𝓝 (0 : ℝ)) (𝓝 y) := hLine0 ▸ hLine.continuous.continuousAt.tendsto
    have hp : ContDiffAt ℝ 2 p 0 := (hq.comp hLine).contDiffAt
    have hMinG : IsLocalMin (fun t => g t + p t) 0 := by
      filter_upwards [hNear hMin, hAbove] with t hLow hUpper
      change g 0 + p 0 ≤ g t + p t
      rw [hEq, show p 0 = q y from congrArg q hLine0]
      exact (show f y + q y ≤ f (line t) + p t from hLow).trans (add_le_add_right hUpper _)
    have hp₂ : deriv (deriv p) 0 = 2 * μ :=
      (secondDeriv_affineLine (f := q) hq.contDiffAt u).trans (by
        simpa only [q, hu, one_pow, mul_one] using twice_fderiv_quadraticPenalty μ y u)
    have hMin₂ := twice_fderiv_nonneg_of_isLocalMin (hg.add hp) hMinG (1 : ℝ)
    rw [twice_fderiv_add_apply hg hp, ← secondDeriv_eq_twice_fderiv_at_zero hg,
      ← secondDeriv_eq_twice_fderiv_at_zero hp, hp₂] at hMin₂
    linarith only [hMin₂, hNeg]
  obtain ⟨y, hy, hPath⟩ :=
    exists_joinedIn_at_radius_of_noLocalMin hρR hF
      (by simpa only [norm_zero] using hρ) hF0 hNoMin
  have hFY : f y + μ * ‖y‖ ^ 2 < D := hPath.mem.2.2
  refine ⟨y, hy, ?_, hPath.mono ?_⟩
  · rw [hy] at hFY
    exact lt_sub_iff_add_lt.mpr hFY
  · intro x hx
    exact ⟨hx.1, (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg ‖x‖))).trans_lt hx.2⟩

/-- An eighth-order negative curvature supplied by one upper-support line
at each point gives the sixth-order exit margin. -/
theorem exists_sixthOrder_exit_of_upper_line
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] {f : V → ℝ}
    {r ρ D κ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hf : ContinuousOn f (ball 0 (2 * ρ * r))) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : V) (2 * ρ * r),
      ∃ u : V, ∃ g : ℝ → ℝ, ‖u‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧ g 0 = f y ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • u) ≤ g t) ∧ deriv (deriv g) 0 < -(2 * (κ / r ^ (8 : ℕ)))) :
    ∃ y, ‖y‖ = ρ * r ∧ f y < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn (ball (0 : V) (2 * ρ * r) ∩ {x | f x < D}) 0 y := by
  have hSmall := mul_pos hρ hr
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hSmall]
  obtain ⟨y, hy, hMargin, hPath⟩ := exists_quadratic_margin_exit_of_upper_line
    hSmall hInside (div_pos hκ (pow_pos hr 8)) hf hEntry hSupport
  refine ⟨y, hy, ?_, hPath⟩
  have hEq : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  rwa [hEq] at hMargin

/-- A negative sum of the curvatures of the basis-line upper supports
provides the required negative-curvature line. -/
theorem exists_sixthOrder_exit_of_basis_upper_lines
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {r ρ D κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hTraceMargin : 2 * κ * (Fintype.card ι : ℝ) < γ)
    (hf : ContinuousOn f (ball 0 (2 * ρ * r))) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r),
      ∃ g : ι → ℝ → ℝ,
        (∀ i, ContDiffAt ℝ 2 (g i) 0 ∧ g i 0 = f y ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
          f (y + t • EuclideanSpace.basisFun ι ℝ i) ≤ g i t) ∧
        (∑ i, deriv (deriv (g i)) 0) ≤ -(γ / r ^ (8 : ℕ))) :
    ∃ y, ‖y‖ = ρ * r ∧ f y < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn (ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r) ∩ {x | f x < D}) 0 y := by
  have hTrace : 2 * (κ / r ^ (8 : ℕ)) * (Fintype.card ι : ℝ) < γ / r ^ (8 : ℕ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right hTraceMargin (pow_pos hr _)
  refine exists_sixthOrder_exit_of_upper_line hr hρ hκ hf hEntry fun y hy => ?_
  obtain ⟨g, hg, hSum⟩ := hSupport y hy
  have hSome : ∃ i, deriv (deriv (g i)) 0 < -(2 * (κ / r ^ (8 : ℕ))) := by
    by_contra! hAll
    have hBound : (∑ _ : ι, -(2 * (κ / r ^ (8 : ℕ)))) ≤ ∑ i, deriv (deriv (g i)) 0 :=
      Finset.sum_le_sum fun i _ => hAll i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hBound
    linarith only [hBound, hTrace, hSum]
  obtain ⟨i, hi⟩ := hSome
  exact ⟨EuclideanSpace.basisFun ι ℝ i, g i, (EuclideanSpace.basisFun ι ℝ).norm_eq_one i,
    (hg i).1, (hg i).2.1, (hg i).2.2, hi⟩

/-- Basis-line upper supports give a collision-free molecular translation
exit in the original strict ground-energy sublevel. -/
theorem exists_groundEnergy_sixthOrder_translation_exit_of_basis_upper_lines
    {A : Type*} [Fintype A] {m : Molecule} (Y : Configuration m)
    (ν : Fin m.nuclei → A) {r ρ D κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hTraceMargin : 2 * κ * (Fintype.card (A × Fin 3) : ℝ) < γ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k))
    (hEntry : groundEnergy m Y < D) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E := groundEnergy m ∘ layout
    (∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      ∃ g : (A × Fin 3) → ℝ → ℝ,
        (∀ i, ContDiffAt ℝ 2 (g i) 0 ∧ g i 0 = E y ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
          E (y + t • EuclideanSpace.basisFun (A × Fin 3) ℝ i) ≤ g i t) ∧
        (∑ i, deriv (deriv (g i)) 0) ≤ -(γ / r ^ (8 : ℕ))) →
    ∃ y, ‖y‖ = ρ * r ∧ groundEnergy m (layout y) < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn {Z | groundEnergy m Z < D} Y (layout y) := by
  intro layout E hSupport
  have hLayout : ContinuousOn layout (ball 0 (2 * ρ * r)) :=
    continuousOn_fragmentTranslatedConfiguration Y ν hSep
  have hZero : layout 0 = Y := fragmentTranslatedConfiguration_zero Y ν hSep
  have hE : ContinuousOn E (ball 0 (2 * ρ * r)) :=
    (groundEnergy_continuous m).comp_continuousOn hLayout
  have hE0 : E 0 < D := by simpa only [E, Function.comp_apply, hZero] using hEntry
  obtain ⟨y, hy, hMargin, hPath⟩ :=
    exists_sixthOrder_exit_of_basis_upper_lines hr hρ hκ hTraceMargin hE hE0 hSupport
  have hImage := hPath.map_continuousOn (hLayout.mono inter_subset_left)
  rw [hZero] at hImage
  exact ⟨y, hy, hMargin, hImage.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)⟩

end Isomerization
