import Isomerization.GroundFragmentTranslationLineExit
import Isomerization.GroundFragmentTranslationEntrance

open Filter Set Metric
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

private theorem real_secondDeriv_eq_twice_fderiv {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ g) 0 1 1 := by
  simpa only [smul_eq_mul, mul_one, zero_add] using secondDeriv_affineLine hg (1 : ℝ)

/-- A negative-curvature upper contact on one line leaves the entrance
level along the direction of the line or its reversal. -/
theorem exists_unit_initial_descent_of_line_upperContact
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {y u : V} {g : ℝ → ℝ} (hu : ‖u‖ = 1) (hg : ContDiffAt ℝ 2 g 0)
    (hContact : g 0 = f y) (hUpper : ∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • u) ≤ g t)
    (hNeg : deriv (deriv g) 0 < 0) :
    ∃ w : V, (w = u ∨ w = -u) ∧ ‖w‖ = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), f (y + t • w) < f y := by
  let F (t : ℝ) := f (y + t • u)
  have hZero : F 0 = f y := by simp [F]
  obtain ⟨σ, hσ, hBelow⟩ := exists_unit_initial_descent_of_upperContact (f := F) hg
    (hContact.trans hZero.symm) hUpper (1 : ℝ) (by norm_num)
    ((real_secondDeriv_eq_twice_fderiv hg).symm.trans_lt hNeg)
  have hSign : σ = 1 ∨ σ = -1 := by
    rw [Real.norm_eq_abs] at hσ
    rcases le_or_gt 0 σ with hs | hs
    · exact Or.inl ((abs_of_nonneg hs).symm.trans hσ)
    · right
      rw [abs_of_neg hs] at hσ
      linarith
  refine ⟨σ • u, ?_, by rw [norm_smul, hσ, hu, one_mul], ?_⟩
  · rcases hSign with rfl | rfl
    · exact Or.inl (one_smul ℝ u)
    · exact Or.inr (neg_one_smul ℝ u)
  · exact hBelow.mono fun t ht => by
      rw [hZero] at ht
      simpa only [F, smul_smul, smul_eq_mul] using ht

/-- Extend a straight initial descent using the existing strict-component
exit and first-sphere stopping lemmas. -/
theorem exists_path_from_initial_ray_of_noLocalMin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {F : V → ℝ}
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hF : ContinuousOn F (ball 0 R))
    (hNoMin : ∀ y ∈ ball (0 : V) R, ¬ IsLocalMin F y)
    {w : V} (hw : ‖w‖ = 1) (hBelow : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (t • w) < F 0) :
    ∃ y, ‖y‖ = ρ ∧ ∃ path : Path (0 : V) y,
      (∀ t, ‖path t‖ ≤ ρ) ∧ ∀ t : unitInterval, 0 < (t : ℝ) → F (path t) < F 0 := by
  obtain ⟨δ, hδ, hBelowδ⟩ := Metric.mem_nhdsWithin_iff.mp hBelow
  let τ := min δ ρ / 2
  have hτ : 0 < τ := half_pos (lt_min hδ hρ)
  have hτδ : τ < δ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_left _ _)
  have hτρ : τ < ρ := (half_lt_self (lt_min hδ hρ)).trans_le (min_le_right _ _)
  let z : V := τ • w
  have hzNorm : ‖z‖ = τ := by simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos hτ, hw, mul_one]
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
  obtain ⟨y, hy, stopped, hStopNorm, hRange, _⟩ :=
    path_truncate_at_first_sphere path (hzNorm.trans_lt hτρ) hb.le
  have hStopLow (t) : F (stopped t) < F 0 := by
    obtain ⟨s, hs⟩ := hRange (mem_range_self t)
    rw [← hs]
    exact (hPath s).2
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
  refine ⟨y, hy, first.trans stopped, ?_, ?_⟩
  · intro t
    rw [Path.trans_apply]
    split_ifs
    · exact hFirstNorm _
    · exact hStopNorm _
  · intro t ht
    rw [Path.trans_apply]
    split_ifs
    · exact hFirstLow _ (mul_pos zero_lt_two ht)
    · exact hStopLow _

/-- Negative one-dimensional upper supports give a path departing
strictly from the entrance level and attaining the quadratic margin. -/
theorem exists_path_from_entrance_of_upper_line
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V] {f : V → ℝ}
    {ρ R μ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hμ : 0 < μ)
    (hf : ContinuousOn f (ball 0 R))
    (hSupport : ∀ y ∈ ball (0 : V) R,
      ∃ u : V, ∃ g : ℝ → ℝ, ‖u‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧ g 0 = f y ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), f (y + t • u) ≤ g t) ∧ deriv (deriv g) 0 < -(2 * μ)) :
    ∃ y, ‖y‖ = ρ ∧ f y < f 0 - μ * ρ ^ 2 ∧ ∃ path : Path (0 : V) y,
      (∀ t, ‖path t‖ ≤ ρ) ∧ ∀ t : unitInterval, 0 < (t : ℝ) → f (path t) < f 0 := by
  let q (x : V) := μ * ‖x‖ ^ 2
  let F (x : V) := f x + q x
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hF : ContinuousOn F (ball 0 R) := hf.add hq.continuous.continuousOn
  have hF0 : F 0 = f 0 := by simp [F, q]
  have hSmall (y : V) (hy : y ∈ ball (0 : V) R) :
      ∃ w : V, ‖w‖ = 1 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), F (y + t • w) < F y := by
    obtain ⟨u, g, hu, hg, hEq, hAbove, hNeg⟩ := hSupport y hy
    let p (t : ℝ) := q (y + t • u)
    have hp : ContDiffAt ℝ 2 p 0 :=
      (hq.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
    have hp₂ : deriv (deriv p) 0 = 2 * μ :=
      (secondDeriv_affineLine (f := q) hq.contDiffAt u).trans (by
        simpa only [q, hu, one_pow, mul_one] using twice_fderiv_quadraticPenalty μ y u)
    have hCurv : deriv (deriv (fun t => g t + p t)) 0 < 0 := by
      rw [real_secondDeriv_eq_twice_fderiv (hg.add hp), twice_fderiv_add_apply hg hp,
        ← real_secondDeriv_eq_twice_fderiv hg, ← real_secondDeriv_eq_twice_fderiv hp, hp₂]
      linarith only [hNeg]
    have hContact : g 0 + p 0 = F y := by simp only [p, zero_smul, add_zero, F, hEq]
    have hUpper : ∀ᶠ t in 𝓝 (0 : ℝ), F (y + t • u) ≤ g t + p t :=
      hAbove.mono fun _ ht => add_le_add_right ht _
    obtain ⟨w, _, hw, hBelow⟩ :=
      exists_unit_initial_descent_of_line_upperContact hu (hg.add hp) hContact hUpper hCurv
    exact ⟨w, hw, hBelow⟩
  have hNoMin (y : V) (hy : y ∈ ball (0 : V) R) : ¬ IsLocalMin F y := by
    intro hMin
    obtain ⟨w, _, hBelow⟩ := hSmall y hy
    let line (t : ℝ) := y + t • w
    have hLine : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    have hZero : line 0 = y := by simp [line]
    have hNear : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 y) :=
      (hZero ▸ hLine.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    obtain ⟨_, hlt, hle⟩ := (hBelow.and (hNear.eventually hMin)).exists
    exact (not_lt_of_ge hle) hlt
  obtain ⟨w, hw, hBelow⟩ := hSmall 0 (mem_ball_self (hρ.trans hρR))
  obtain ⟨y, hy, path, hNorm, hDescent⟩ := exists_path_from_initial_ray_of_noLocalMin
    hρ hρR hF hNoMin hw (by simpa only [zero_add] using hBelow)
  have hY := hDescent 1 (by norm_num)
  rw [path.target, hF0] at hY
  change f y + μ * ‖y‖ ^ 2 < f 0 at hY
  rw [hy] at hY
  refine ⟨y, hy, lt_sub_iff_add_lt.mpr hY, path, hNorm, fun t ht => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hμ.le (sq_nonneg ‖path t‖))).trans_lt
    ((hDescent t ht).trans_eq hF0)

/-- The physical fragment path leaves its original ground energy
immediately under one-dimensional upper supports. -/
theorem exists_groundEnergy_sixthOrder_translation_from_entrance_of_upper_line
    {A : Type*} [Fintype A] {m : Molecule} (Y : Configuration m) (ν : Fin m.nuclei → A)
    {r ρ κ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k)) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E := groundEnergy m ∘ layout
    (∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      ∃ u : FragmentDisplacements A, ∃ g : ℝ → ℝ, ‖u‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧ g 0 = E y ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), E (y + t • u) ≤ g t) ∧ deriv (deriv g) 0 < -(2 * (κ / r ^ (8 : ℕ)))) →
    ∃ y : FragmentDisplacements A, ‖y‖ = ρ * r ∧
      groundEnergy m (layout y) < groundEnergy m Y - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      ∃ (displacement : Path (0 : FragmentDisplacements A) y)
        (configuration : Path Y (layout y)),
        (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
        (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
        (∀ (t : unitInterval) (j : Fin m.nuclei),
          (configuration t).val j = Y.val j + fragmentBlockDisplacement (displacement t) (ν j)) ∧
        ∀ t : unitInterval, 0 < (t : ℝ) → groundEnergy m (configuration t) < groundEnergy m Y := by
  intro layout E hSupport
  have hLayout : ContinuousOn layout (ball 0 (2 * ρ * r)) :=
    continuousOn_fragmentTranslatedConfiguration Y ν hSep
  have hZero : layout 0 = Y := fragmentTranslatedConfiguration_zero Y ν hSep
  have hE : ContinuousOn E (ball 0 (2 * ρ * r)) :=
    (groundEnergy_continuous m).comp_continuousOn hLayout
  have hEZero : E 0 = groundEnergy m Y := congrArg (groundEnergy m) hZero
  have hRadius : 0 < ρ * r := mul_pos hρ hr
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hRadius]
  obtain ⟨y, hy, hExit, displacement, hNorm, hDescent⟩ :=
    exists_path_from_entrance_of_upper_line hRadius hInside (div_pos hκ (pow_pos hr 8)) hE hSupport
  have hBall (t : unitInterval) : displacement t ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right]
    exact (hNorm t).trans_lt hInside
  have hRange : range displacement ⊆ ball (0 : FragmentDisplacements A) (2 * ρ * r) := by
    rintro _ ⟨t, rfl⟩
    exact hBall t
  let configuration : Path Y (layout y) :=
    (displacement.map' (hLayout.mono hRange)).cast hZero.symm rfl
  have hConfig (t : unitInterval) : configuration t = layout (displacement t) := rfl
  have hScale : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  refine ⟨y, hy, ?_, displacement, configuration, hNorm, hConfig, ?_, ?_⟩
  · rw [hEZero, hScale] at hExit
    exact hExit
  · intro t j
    rw [hConfig t]
    exact fragmentTranslatedConfiguration_apply Y ν hSep (hBall t) j
  · intro t ht
    rw [hConfig t]
    exact (hDescent t ht).trans_eq hEZero

/-- A negative sum of actual basis-line curvatures suffices for the
physical entrance path. -/
theorem exists_groundEnergy_sixthOrder_translation_from_entrance_of_basis_upper_lines
    {A : Type*} [Fintype A] {m : Molecule} (Y : Configuration m) (ν : Fin m.nuclei → A)
    {r ρ κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hTraceMargin : 2 * κ * (Fintype.card (A × Fin 3) : ℝ) < γ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k)) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E := groundEnergy m ∘ layout
    (∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      ∃ g : (A × Fin 3) → ℝ → ℝ,
        (∀ i, ContDiffAt ℝ 2 (g i) 0 ∧ g i 0 = E y ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
          E (y + t • EuclideanSpace.basisFun (A × Fin 3) ℝ i) ≤ g i t) ∧
        (∑ i, deriv (deriv (g i)) 0) ≤ -(γ / r ^ (8 : ℕ))) →
    ∃ y : FragmentDisplacements A, ‖y‖ = ρ * r ∧
      groundEnergy m (layout y) < groundEnergy m Y - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      ∃ (displacement : Path (0 : FragmentDisplacements A) y)
        (configuration : Path Y (layout y)),
        (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
        (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
        (∀ (t : unitInterval) (j : Fin m.nuclei),
          (configuration t).val j = Y.val j + fragmentBlockDisplacement (displacement t) (ν j)) ∧
        ∀ t : unitInterval, 0 < (t : ℝ) → groundEnergy m (configuration t) < groundEnergy m Y := by
  intro layout E hSupport
  have hTrace : 2 * (κ / r ^ (8 : ℕ)) * (Fintype.card (A × Fin 3) : ℝ) < γ / r ^ (8 : ℕ) := by
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right hTraceMargin (pow_pos hr _)
  refine exists_groundEnergy_sixthOrder_translation_from_entrance_of_upper_line Y ν hr hρ hκ hSep
    fun y hy => ?_
  obtain ⟨g, hg, hSum⟩ := hSupport y hy
  have hSome : ∃ i, deriv (deriv (g i)) 0 < -(2 * (κ / r ^ (8 : ℕ))) := by
    by_contra! hAll
    have hBound : (∑ _ : A × Fin 3, -(2 * (κ / r ^ (8 : ℕ)))) ≤ ∑ i, deriv (deriv (g i)) 0 :=
      Finset.sum_le_sum fun i _ => hAll i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hBound
    linarith only [hBound, hTrace, hSum]
  obtain ⟨i, hi⟩ := hSome
  exact ⟨EuclideanSpace.basisFun (A × Fin 3) ℝ i, g i, (EuclideanSpace.basisFun (A × Fin 3) ℝ).norm_eq_one i,
    (hg i).1, (hg i).2.1, (hg i).2.2, hi⟩

end Isomerization
