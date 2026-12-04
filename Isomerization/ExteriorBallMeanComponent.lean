import Isomerization.Descent
import Isomerization.SpatialBallSubmean
import Mathlib.Topology.Order.IntermediateValue

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

/-- At a minimum, equality with the ball average forces the field to
equal its centre value throughout the ball. -/
theorem eqOn_ball_of_min_of_ballMean {f : Spatial → ℝ} {p : Spatial} {R : ℝ}
    (hf : ContinuousOn f (closedBall p R))
    (hMin : ∀ y ∈ closedBall p R, f p ≤ f y)
    (hMean : (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p) :
    EqOn f (fun _ => f p) (ball p R) := by
  have hInt : IntegrableOn f (ball p R) :=
    (hf.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall
  have hCInt : IntegrableOn (fun _ : Spatial => f p) (ball p R) :=
    integrableOn_const measure_ball_lt_top.ne
  have hNN : 0 ≤ᵐ[volume.restrict (ball p R)] fun y => f y - f p :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy =>
      sub_nonneg.mpr (hMin y (ball_subset_closedBall hy))
  have hZero : (∫ y in ball p R, f y - f p) = 0 := by
    rw [integral_sub hInt hCInt, hMean, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, sub_self]
  have hAE : f =ᵐ[volume.restrict (ball p R)] fun _ => f p :=
    ((integral_eq_zero_iff_of_nonneg_ae hNN (hInt.sub hCInt)).mp hZero).mono
      fun y hy => sub_eq_zero.mp hy
  exact Measure.eqOn_open_of_ae_eq hAE isOpen_ball (hf.mono ball_subset_closedBall) continuousOn_const

/-- A strict sublevel component of a field with the local ball mean
property cannot have compact closure entirely inside its open domain.
The statement also covers a field that is locally constant at the
minimizer. -/
theorem strict_component_closure_not_compact_inside_of_ballMean
    {Ω : Set Spatial} (hΩ : IsOpen Ω) {f : Spatial → ℝ} (hf : ContinuousOn f Ω)
    (hMean : ∀ p ∈ Ω, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    {θ : ℝ} {x : Spatial} (hx : x ∈ Ω) (hxθ : f x < θ)
    (hClosure : closure (pathComponentIn (Ω ∩ {y | f y < θ}) x) ⊆ Ω) :
    ¬ IsCompact (closure (pathComponentIn (Ω ∩ {y | f y < θ}) x)) := by
  let U := Ω ∩ {y | f y < θ}
  let C := pathComponentIn U x
  intro hCompact
  have hxU : x ∈ U := ⟨hx, hxθ⟩
  have hxC : x ∈ C := mem_pathComponentIn_self hxU
  have hU : IsOpen U := hf.isOpen_inter_preimage hΩ isOpen_Iio
  have hCOpen : IsOpen C := hU.pathComponentIn x
  have hF : ContinuousOn f (closure C) := hf.mono hClosure
  obtain ⟨p, hp, hMin⟩ := hCompact.exists_isMinOn ⟨x, subset_closure hxC⟩ hF
  let M := closure C ∩ {y | f y = f p}
  have hpM : p ∈ M := ⟨hp, rfl⟩
  have hMClosed : IsClosed M := by
    obtain ⟨L, hL, hEq⟩ := continuousOn_iff_isClosed.mp hF {f p} isClosed_singleton
    change IsClosed (closure C ∩ f ⁻¹' {f p})
    rw [inter_comm, hEq]
    exact hL.inter isClosed_closure
  have hMOpen : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyΩ : y ∈ Ω := hClosure hy.1
    have hyθ : f y < θ := hy.2.trans_lt ((hMin (subset_closure hxC)).trans_lt hxθ)
    have hyC : y ∈ C := mem_pathComponentIn_of_mem_closure_of_isOpen hU ⟨hyΩ, hyθ⟩ hy.1
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hCOpen.mem_nhds hyC)
    obtain ⟨η, hη, hMeanY⟩ := hMean y hyΩ
    let r := min δ η / 2
    have hSmall := half_lt_self (lt_min hδ hη)
    have hr : 0 < r := half_pos (lt_min hδ hη)
    have hrC : closedBall y r ⊆ C :=
      (closedBall_subset_ball (hSmall.trans_le (min_le_left _ _))).trans hBall
    have hrΩ : closedBall y r ⊆ Ω := hrC.trans fun z hz => (pathComponentIn_subset hz : z ∈ U).1
    have hEq := eqOn_ball_of_min_of_ballMean (hf.mono hrΩ)
      (fun z hz => hy.2.le.trans (hMin (subset_closure (hrC hz))))
      (hMeanY r hr (hSmall.trans_le (min_le_right _ _)))
    refine mem_of_superset (ball_mem_nhds y hr) fun z hz => ?_
    exact ⟨subset_closure (hrC (ball_subset_closedBall hz)), (hEq hz).trans hy.2⟩
  have hAll : (univ : Set Spatial) ⊆ M := isPreconnected_univ.subset_of_closure_inter_subset hMOpen
    ⟨p, mem_univ _, hpM⟩ fun _ hz => by simpa only [hMClosed.closure_eq] using hz.1
  have hMCompact : IsCompact M := hCompact.of_isClosed_subset hMClosed inter_subset_left
  exact hMCompact.ne_univ (eq_univ_of_univ_subset hAll)

/-- Such a strict component either reaches arbitrary radii or has a
closure point outside the domain. -/
theorem strict_component_unbounded_or_boundary_of_ballMean
    {Ω : Set Spatial} (hΩ : IsOpen Ω) {f : Spatial → ℝ} (hf : ContinuousOn f Ω)
    (hMean : ∀ p ∈ Ω, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    {θ : ℝ} {x : Spatial} (hx : x ∈ Ω) (hxθ : f x < θ) :
    (∀ R : ℝ, ∃ y, JoinedIn (Ω ∩ {z | f z < θ}) x y ∧ R ≤ ‖y‖) ∨
      ∃ y ∈ closure (pathComponentIn (Ω ∩ {z | f z < θ}) x), y ∉ Ω := by
  let C := pathComponentIn (Ω ∩ {z | f z < θ}) x
  classical
  by_cases hFar : ∀ R : ℝ, ∃ y ∈ C, R ≤ ‖y‖
  · exact Or.inl hFar
  right
  push_neg at hFar
  obtain ⟨R, hR⟩ := hFar
  have hC : C ⊆ closedBall 0 R := fun _ hy => mem_closedBall.mpr (by
    simpa only [dist_zero_right] using (hR _ hy).le)
  have hCompact := (isCompact_closedBall (0 : Spatial) R).of_isClosed_subset isClosed_closure
    (closure_minimal hC isClosed_closedBall)
  by_contra! hInside
  exact strict_component_closure_not_compact_inside_of_ballMean hΩ hf hMean hx hxθ hInside hCompact

/-- The common exterior of finitely many labelled obstacle balls. -/
def labelledBallExterior {ι : Type*} (c : ι → Spatial) (r : ι → ℝ) : Set Spatial :=
  {y | ∀ i, r i < dist y (c i)}

theorem isOpen_labelledBallExterior {ι : Type*} [Finite ι] (c : ι → Spatial) (r : ι → ℝ) :
    IsOpen (labelledBallExterior c r) := by
  rw [show labelledBallExterior c r = ⋂ i, {y | r i < dist y (c i)} by
    ext y; simp only [labelledBallExterior, mem_setOf_eq, mem_iInter]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.dist continuous_const)

/-- A strict path in the exterior either has arbitrarily distant endpoints
or reaches the boundary of one of the enlarged balls with all other
enlarged balls still excluded at that endpoint. -/
theorem strict_component_unbounded_or_contact_shell_of_ballMean
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Spatial) (r s : ι → ℝ)
    (hrs : ∀ i, r i < s i) {f : Spatial → ℝ}
    (hf : ContinuousOn f (labelledBallExterior c r))
    (hMean : ∀ p ∈ labelledBallExterior c r, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    {θ : ℝ} {x : Spatial} (hx : ∀ i, s i ≤ dist x (c i)) (hxθ : f x < θ) :
    let U := labelledBallExterior c r ∩ {y | f y < θ}
    (∀ R : ℝ, ∃ y, JoinedIn U x y ∧ R ≤ ‖y‖) ∨
      ∃ y, JoinedIn U x y ∧ (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
  intro U
  have hxΩ : x ∈ labelledBallExterior c r := fun i => (hrs i).trans_le (hx i)
  have hxU : x ∈ U := ⟨hxΩ, hxθ⟩
  rcases strict_component_unbounded_or_boundary_of_ballMean
    (isOpen_labelledBallExterior c r) hf hMean hxΩ hxθ with hFar | ⟨p, hp, hpNot⟩
  · exact Or.inl hFar
  right
  have hpNear : ∃ i, dist p (c i) ≤ r i := by
    by_contra! h
    exact hpNot h
  obtain ⟨i, hi⟩ := hpNear
  let V := {y : Spatial | dist y (c i) < s i}
  have hV : IsOpen V := isOpen_lt (continuous_id.dist continuous_const) continuous_const
  obtain ⟨b, hbV, hb⟩ := mem_closure_iff.mp hp V hV (hi.trans_lt (hrs i))
  let δ (y : Spatial) := (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun j => dist y (c j) - s j)
  have hδ : Continuous δ := Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ =>
    (continuous_id.dist continuous_const).sub continuous_const
  have hxδ : 0 ≤ δ x := (Finset.le_inf'_iff _ _).mpr fun j _ => sub_nonneg.mpr (hx j)
  have hbδ : δ b < 0 := (Finset.inf'_le _ (Finset.mem_univ i)).trans_lt (sub_neg.mpr hbV)
  let C := pathComponentIn U x
  have hConn : IsPathConnected (δ '' C) := (isPathConnected_pathComponentIn hxU).image hδ
  obtain ⟨y, hy, hyδ⟩ := hConn.isConnected.isPreconnected.ordConnected.out
    (mem_image_of_mem δ hb) (mem_image_of_mem δ (mem_pathComponentIn_self hxU))
    ⟨hbδ.le, hxδ⟩
  have hAll (j : ι) : s j ≤ dist y (c j) := sub_nonneg.mp (hyδ ▸ Finset.inf'_le
    (fun k => dist y (c k) - s k) (Finset.mem_univ j))
  obtain ⟨j, _, hj⟩ := (Finset.univ : Finset ι).exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => dist y (c j) - s j)
  exact ⟨y, hy, hAll, j, sub_eq_zero.mp (hj.symm.trans hyδ)⟩

end Isomerization
