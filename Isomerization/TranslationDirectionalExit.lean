import Isomerization.EmptyFragmentsNegativeCurvature
import Isomerization.ExteriorSuperharmonicDescent
import Isomerization.TranslationRayleighSecondVariation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter Set Metric
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

/-- The quadratic radial penalty adds twice its coefficient in every unit direction. -/
theorem twice_fderiv_quadraticPenalty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) (x u : E) :
    fderiv ℝ (fderiv ℝ (fun y : E => μ * ‖y‖ ^ (2 : ℕ))) x u u = 2 * μ * ‖u‖ ^ 2 := by
  have hD : fderiv ℝ (fun y : E => μ * ‖y‖ ^ (2 : ℕ)) =
      fun y => (2 * μ) • innerSL ℝ y := by
    funext y
    have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul μ).fderiv
    exact h.trans (by rw [two_smul, smul_add, two_mul, add_smul])
  rw [hD]
  have h := ((innerSL ℝ (E := E)).hasFDerivAt (x := x)).const_smul (2 * μ)
  change HasFDerivAt (fun y => (2 * μ) • innerSL ℝ y) ((2 * μ) • innerSL ℝ (E := E)) x at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, real_inner_self_eq_norm_sq]

/-- A strict component in an open ball with no interior local minima must
reach outside every smaller radius. The entrance may be any point of
the strict sublevel in the open ball. -/
theorem exists_joinedIn_outside_radius_of_noLocalMin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {F : V → ℝ} {ρ R D : ℝ} {z : V}
    (hρR : ρ < R) (hF : ContinuousOn F (ball 0 R))
    (hz : z ∈ ball (0 : V) R) (hEntry : F z < D)
    (hNoMin : ∀ y ∈ ball (0 : V) R, ¬ IsLocalMin F y) :
    ∃ y, ρ < ‖y‖ ∧ JoinedIn (ball (0 : V) R ∩ {x | F x < D}) z y := by
  let O : Set V := ball 0 R
  let U : Set V := O ∩ {y | F y < D}
  let C := pathComponentIn U z
  have hzU : z ∈ U := ⟨hz, hEntry⟩
  by_contra! hNo
  have hSub : C ⊆ closedBall 0 ρ := by
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun hyρ => hNo y hyρ hy)
  have hClosure : closure C ⊆ closedBall 0 ρ := closure_minimal hSub isClosed_closedBall
  obtain ⟨y, hy, hLocal⟩ := strict_component_has_localMin_of_compact_closure
    isOpen_ball hF hzU ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hClosure)
    (hClosure.trans (closedBall_subset_ball hρR))
  exact hNoMin y hy hLocal

/-- The same strict component meets the target sphere when the entrance is
strictly inside it. -/
theorem exists_joinedIn_at_radius_of_noLocalMin
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {F : V → ℝ} {ρ R D : ℝ} {z : V}
    (hρR : ρ < R) (hF : ContinuousOn F (ball 0 R))
    (hz : ‖z‖ < ρ) (hEntry : F z < D)
    (hNoMin : ∀ y ∈ ball (0 : V) R, ¬ IsLocalMin F y) :
    ∃ y, ‖y‖ = ρ ∧ JoinedIn (ball (0 : V) R ∩ {x | F x < D}) z y := by
  let U : Set V := ball (0 : V) R ∩ {y | F y < D}
  let C := pathComponentIn U z
  have hzR : z ∈ ball (0 : V) R := by
    rw [mem_ball, dist_zero_right]
    exact hz.trans hρR
  have hzU : z ∈ U := ⟨hzR, hEntry⟩
  obtain ⟨x, hx, hPath⟩ := exists_joinedIn_outside_radius_of_noLocalMin hρR hF hzR hEntry hNoMin
  have hImage : IsPathConnected ((fun y : V => ‖y‖) '' C) :=
    (isPathConnected_pathComponentIn hzU).image continuous_norm
  have hAt : ρ ∈ ((fun y : V => ‖y‖) '' C) :=
    hImage.isConnected.isPreconnected.ordConnected.out ⟨z, mem_pathComponentIn_self hzU, rfl⟩
      ⟨x, hPath, rfl⟩ ⟨hz.le, hx.le⟩
  obtain ⟨y, hy, hY⟩ := hAt
  exact ⟨y, hY, hy⟩

/-- A uniformly negative unit-direction curvature of pointwise upper
supports forces a radial exit in the same physical strict sublevel. -/
theorem exists_quadratic_margin_exit_of_upper_direction
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {ρ R D μ γ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hμ : 0 < μ) (hMargin : 2 * μ < γ)
    (hf : ContinuousOn f (ball 0 R)) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) R,
      ∃ g : EuclideanSpace ℝ ι → ℝ, ∃ u : EuclideanSpace ℝ ι,
        ContDiffAt ℝ 2 g y ∧ g y = f y ∧ (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ g) y u u ≤ -γ) :
    ∃ y, ‖y‖ = ρ ∧ f y < D - μ * ρ ^ 2 ∧
      JoinedIn (ball (0 : EuclideanSpace ℝ ι) R ∩ {x | f x < D}) 0 y := by
  let V := EuclideanSpace ℝ ι
  let q (y : V) := μ * ‖y‖ ^ (2 : ℕ)
  let F (y : V) := f y + q y
  let O : Set V := ball 0 R
  let U : Set V := O ∩ {y | F y < D}
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hF : ContinuousOn F O := hf.add hq.continuous.continuousOn
  have hF0 : F 0 < D := by simpa [F, q] using hEntry
  have hNoMin (y : V) (hy : y ∈ O) : ¬ IsLocalMin F y := by
    intro hMin
    obtain ⟨g, u, hg, hEq, hAbove, hu, hNeg⟩ := hSupport y hy
    have hMinG : IsLocalMin (fun x => g x + q x) y := by
      filter_upwards [hMin, hAbove] with x hLow hUpper
      change g y + q y ≤ g x + q x
      rw [hEq]
      exact (show f y + q y ≤ f x + q x from hLow).trans (add_le_add_right hUpper _)
    have h := twice_fderiv_nonneg_of_isLocalMin (hg.add hq.contDiffAt) hMinG u
    rw [twice_fderiv_add_apply hg hq.contDiffAt, twice_fderiv_quadraticPenalty μ y u, hu, one_pow, mul_one] at h
    linarith only [h, hNeg, hMargin]
  obtain ⟨y, hY, hJoined⟩ := exists_joinedIn_at_radius_of_noLocalMin hρR hF
    (by simpa only [norm_zero] using hρ) hF0 hNoMin
  have hFY : f y + μ * ‖y‖ ^ 2 < D := hJoined.mem.2.2
  refine ⟨y, hY, ?_, hJoined.mono ?_⟩
  · rw [hY] at hFY
    linarith only [hFY]
  · intro x hx
    refine ⟨hx.1, ?_⟩
    change f x < D
    have hxF : f x + μ * ‖x‖ ^ 2 < D := hx.2
    linarith only [hxF, mul_nonneg hμ.le (sq_nonneg ‖x‖)]

/-- With a uniformly controlled mixed Hessian and trace in the frozen
upper supports, empty-fragment curvature provides a sixth-order exit. -/
theorem exists_sixthOrder_exit_of_upper_mixed
    {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {r ρ D κ d : ℝ} (hr : 1 ≤ r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hMargin : 2 * κ < d / (Fintype.card ι : ℝ))
    (hf : ContinuousOn f (ball 0 (2 * ρ * r))) (hEntry : f 0 < D)
    (hSupport : ∀ y ∈ ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r),
      ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffAt ℝ 2 g y ∧ g y = f y ∧
        (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        let b := EuclideanSpace.basisFun ι ℝ
        (∑ k, fderiv ℝ (fderiv ℝ g) y (b k) (b k)) ≤ d / r ^ (3 : ℕ) ∧
        ∃ i j, i ≠ j ∧ d / r ^ (3 : ℕ) ≤ |fderiv ℝ (fderiv ℝ g) y (b i) (b j)|) :
    ∃ y, ‖y‖ = ρ * r ∧ f y < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn (ball (0 : EuclideanSpace ℝ ι) (2 * ρ * r) ∩ {x | f x < D}) 0 y := by
  let γ := d / (Fintype.card ι : ℝ)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hSmall : 0 < ρ * r := mul_pos hρ hr₀
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hSmall]
  have hPenalty : 0 < κ / r ^ (8 : ℕ) := div_pos hκ (pow_pos hr₀ _)
  have hGap : 2 * (κ / r ^ (8 : ℕ)) < γ / r ^ (8 : ℕ) := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hMargin (pow_pos hr₀ _)
  have hγ : 0 ≤ γ := by
    dsimp only [γ]
    linarith only [hMargin, hκ]
  have hRayleigh (y : EuclideanSpace ℝ ι) (hy : y ∈ ball 0 (2 * ρ * r)) :
      ∃ g : EuclideanSpace ℝ ι → ℝ, ∃ u : EuclideanSpace ℝ ι,
        ContDiffAt ℝ 2 g y ∧ g y = f y ∧ (∀ᶠ x in 𝓝 y, f x ≤ g x) ∧
        ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ g) y u u ≤ -(γ / r ^ (8 : ℕ)) := by
    obtain ⟨g, hg, hEq, hAbove, hTrace, i, j, hij, hMixed⟩ := hSupport y hy
    let b := EuclideanSpace.basisFun ι ℝ
    have hSymm := hg.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)
    obtain ⟨u, hu, hNeg⟩ :=
      exists_unit_quadratic_le_neg_card_div_of_mixed_entry (fderiv ℝ (fderiv ℝ g) y)
        (fun v w => hSymm.eq v w) b b.orthonormal hij hMixed hTrace
    have hScale : γ / r ^ (8 : ℕ) ≤ (d / r ^ (3 : ℕ)) / (Fintype.card ι : ℝ) := by
      calc
        _ ≤ γ / r ^ (3 : ℕ) := div_le_div_of_nonneg_left hγ (pow_pos hr₀ 3)
          (pow_le_pow_right₀ hr (show (3 : ℕ) ≤ 8 by decide))
        _ = _ := div_right_comm _ _ _
    exact ⟨g, u, hg, hEq, hAbove, hu, hNeg.trans (neg_le_neg hScale)⟩
  obtain ⟨y, hy, hExit, hPath⟩ :=
    exists_quadratic_margin_exit_of_upper_direction hSmall hInside hPenalty hGap hf hEntry hRayleigh
  refine ⟨y, hy, ?_, hPath⟩
  have hEq : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  rwa [hEq] at hExit

end Isomerization
