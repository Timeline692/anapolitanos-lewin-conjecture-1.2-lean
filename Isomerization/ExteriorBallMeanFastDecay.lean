import Isomerization.ExteriorBallMeanComponent
import Isomerization.CoulombExteriorPoleAverage
import Isomerization.ClosePairSpectatorExteriorPath

open Filter MeasureTheory Metric Set

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- A continuous nonnegative field with the local ball mean property on
a connected open spatial set has no zero unless it vanishes throughout. -/
theorem eqOn_zero_of_nonneg_of_localBallMean
    {Ω : Set Spatial} (hΩ : IsOpen Ω) (hConn : IsPreconnected Ω)
    {f : Spatial → ℝ} (hf : ContinuousOn f Ω) (hNonneg : ∀ x ∈ Ω, 0 ≤ f x)
    (hMean : ∀ p ∈ Ω, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    {p : Spatial} (hp : p ∈ Ω) (hZero : f p = 0) : EqOn f 0 Ω := by
  let M := f ⁻¹' ({0} : Set ℝ) ∩ Ω
  have hMOpen : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx₀ : f x = 0 := hx.1
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx.2)
    obtain ⟨η, hη, hMeanX⟩ := hMean x hx.2
    let r := min δ η / 2
    have hr : 0 < r := half_pos (lt_min hδ hη)
    have hSmall : r < min δ η := half_lt_self (lt_min hδ hη)
    have hClosed : closedBall x r ⊆ Ω :=
      (closedBall_subset_ball (hSmall.trans_le (min_le_left _ _))).trans hBall
    have hEq := eqOn_ball_of_min_of_ballMean (hf.mono hClosed)
      (fun y hy => hx₀.trans_le (hNonneg y (hClosed hy)))
      (hMeanX r hr (hSmall.trans_le (min_le_right _ _)))
    exact mem_of_superset (ball_mem_nhds x hr) fun y hy =>
      ⟨(hEq hy).trans hx₀, hClosed (ball_subset_closedBall hy)⟩
  obtain ⟨K, hK, hMK⟩ := continuousOn_iff_isClosed.mp hf {0} isClosed_singleton
  change M = K ∩ Ω at hMK
  have hClosure : closure M ⊆ K := closure_minimal (by rw [hMK]; exact inter_subset_left) hK
  have hAll : Ω ⊆ M := hConn.subset_of_closure_inter_subset hMOpen
    ⟨p, hp, hZero, hp⟩ (fun x hx => by rw [hMK]; exact ⟨hClosure hx.1, hx.2⟩)
  exact fun x hx => (hAll hx).1

private theorem isPreconnected_norm_gt {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {x : Spatial | R < ‖x‖} := by
  apply IsConnected.isPreconnected
  apply IsPathConnected.isConnected
  obtain ⟨p, hp⟩ := exists_norm_eq Spatial (by linarith : 0 ≤ R + 1)
  refine isPathConnected_iff.mpr ⟨⟨p, by change R < ‖p‖; linarith⟩, fun x hx y hy => ?_⟩
  change R < ‖x‖ at hx
  change R < ‖y‖ at hy
  have hmin : R < min ‖x‖ ‖y‖ := lt_min hx hy
  have hPath := joinedIn_spatial_exterior (0 : Spatial) (hR.trans_lt hmin) (x := x) (y := y)
    (by simpa only [dist_zero_right] using min_le_left ‖x‖ ‖y‖)
    (by simpa only [dist_zero_right] using min_le_right ‖x‖ ‖y‖)
  exact hPath.mono fun z hz => hmin.trans_le (by simpa only [dist_zero_right] using hz)

set_option maxHeartbeats 7500000 in
/-- A spatial field with the local ball mean property and inverse-square
decay either takes a strict negative value beyond the given radius or
vanishes on the whole exterior. Comparison with a Coulomb pole gives
this sign dichotomy directly. -/
theorem negative_or_eqOn_zero_of_exterior_ballMean_of_inverseSquare
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) {f : Spatial → ℝ}
    (hf : ContinuousOn f {x | R < ‖x‖})
    (hMean : ∀ p : Spatial, R < ‖p‖ → ∃ η > 0, ∀ s > 0, s < η →
      (∫ y in ball p s, f y) = (volume : Measure Spatial).real (ball p s) * f p)
    (hDecay : ∀ x : Spatial, R < ‖x‖ → |f x| ≤ C / ‖x‖ ^ (2 : ℕ)) :
    (∃ x : Spatial, R < ‖x‖ ∧ f x < 0) ∨ EqOn f 0 {x | R < ‖x‖} := by
  by_contra! h
  have hΩ : IsOpen {x : Spatial | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hPos (x : Spatial) (hx : R < ‖x‖) : 0 < f x := by
    refine lt_of_le_of_ne (h.1 x hx) ?_
    intro hZero
    exact h.2 (eqOn_zero_of_nonneg_of_localBallMean hΩ (isPreconnected_norm_gt hR)
      hf h.1 hMean hx hZero.symm)
  let S := R + 1
  have hS : R < S := lt_add_one _
  have hS₀ : 0 < S := hR.trans_lt hS
  have hSphere : sphere (0 : Spatial) S ⊆ {x : Spatial | R < ‖x‖} := fun x hx =>
    hS.trans_eq (by simpa only [dist_zero_right] using (mem_sphere.mp hx).symm)
  obtain ⟨p, hp, hpMin⟩ := (isCompact_sphere (0 : Spatial) S).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hS₀.le) (hf.mono hSphere)
  let a := S * f p
  have ha : 0 < a := mul_pos hS₀ (hPos p (hSphere hp))
  let g (x : Spatial) := f x - a * invDistance x 0
  let Ω := {x : Spatial | S < ‖x‖}
  let K := {x : Spatial | S ≤ ‖x‖}
  have hOpen : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hClosed : IsClosed K := isClosed_le continuous_const continuous_norm
  have hKΩ : K ⊆ {x : Spatial | R < ‖x‖} := fun _ hx => hS.trans_le hx
  have hΩK : Ω ⊆ K := fun x hx => (show S < ‖x‖ from hx).le
  have hPole : ContinuousOn (fun x : Spatial => invDistance x 0) ({0}ᶜ : Set Spatial) :=
    (contDiffOn_invDistance_pole 0).continuousOn
  have hKPole : K ⊆ ({0}ᶜ : Set Spatial) := fun x hx =>
    norm_ne_zero_iff.mp ((hS₀.trans_le hx).ne')
  have hg : ContinuousOn g K := (hf.mono hKΩ).sub (continuousOn_const.mul (hPole.mono hKPole))
  have hgMean (x : Spatial) (hx : x ∈ Ω) : ∃ η > 0, ∀ s > 0, s < η →
      (∫ y in ball x s, g y) = (volume : Measure Spatial).real (ball x s) * g x := by
    obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hx)
    obtain ⟨η, hη, hAvg⟩ := hMean x (hKΩ (hΩK hx))
    refine ⟨min δ η, lt_min hδ hη, fun s hs hsη => ?_⟩
    have hSmall : closedBall x s ⊆ Ω :=
      (closedBall_subset_ball (hsη.trans_le (min_le_left _ _))).trans hBall
    have hPoleInt : IntegrableOn (fun y : Spatial => invDistance y 0) (ball x s) :=
      ((hPole.mono (hSmall.trans (hΩK.trans hKPole))).integrableOn_compact
        (isCompact_closedBall x s)).mono_set ball_subset_closedBall
    have hfInt : IntegrableOn f (ball x s) :=
      ((hf.mono (hSmall.trans (hΩK.trans hKΩ))).integrableOn_compact
        (isCompact_closedBall x s)).mono_set ball_subset_closedBall
    have hsPole : s < dist x 0 := by
      by_contra! hbad
      have h0 := hSmall (show (0 : Spatial) ∈ closedBall x s by
        rw [mem_closedBall, dist_comm]; exact hbad)
      change S < ‖(0 : Spatial)‖ at h0
      rw [norm_zero] at h0
      exact (not_lt_of_ge hS₀.le) h0
    change (∫ y in ball x s, f y - a * invDistance y 0) = _
    rw [integral_sub hfInt (hPoleInt.const_mul a), integral_const_mul,
      hAvg s hs (hsη.trans_le (min_le_right _ _)), integral_ball_invDistance_eq 0 x hs hsPole]
    dsimp only [g]
    ring
  have hBoundary (x : Spatial) (hx : ‖x‖ = S) : 0 ≤ g x := by
    have hFx := hpMin (mem_sphere.mpr (by rwa [dist_zero_right]))
    change 0 ≤ f x - a * (dist x 0)⁻¹
    rw [dist_zero_right, hx, show a * S⁻¹ = f p by dsimp only [a]; field_simp]
    exact sub_nonneg.mpr hFx
  have hCompare (x : Spatial) (hx : x ∈ Ω) : 0 ≤ g x := by
    by_contra! hG
    let θ := g x / 2
    have hθ : θ < 0 := div_neg_of_neg_of_pos hG (by norm_num)
    have hGθ : g x < θ := by dsimp only [θ]; linarith
    rcases strict_component_unbounded_or_boundary_of_ballMean hOpen (hg.mono hΩK) hgMean hx hGθ with
      hFar | ⟨y, hy, hyNot⟩
    · let B := max (max (S + 1) 1) ((C + a) / (-θ) + 1)
      obtain ⟨y, hJoin, hyB⟩ := hFar B
      have hy₁ : 1 ≤ ‖y‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hyB)
      have hy₀ := zero_lt_one.trans_le hy₁
      have hDy := (abs_le.mp (hDecay y (hKΩ (hΩK hJoin.target_mem.1)))).1
      have hTail : C / ‖y‖ ^ (2 : ℕ) ≤ C / ‖y‖ :=
        div_le_div_of_nonneg_left hC hy₀ (by simpa only [pow_one] using pow_le_pow_right₀ hy₁ (by decide : 1 ≤ 2))
      have hSmall : (C + a) / ‖y‖ < -θ := by
        apply (div_lt_iff₀ hy₀).2
        have hb := (le_max_right _ _).trans hyB
        have h := (div_lt_iff₀ (neg_pos.mpr hθ)).1 (show (C + a) / (-θ) < ‖y‖ by linarith only [hb])
        simpa only [mul_comm ‖y‖ (-θ)] using h
      have hStrict : g y < θ := hJoin.target_mem.2
      dsimp only [g, invDistance] at hStrict
      rw [dist_zero_right, ← div_eq_mul_inv] at hStrict
      rw [add_div] at hSmall
      linarith only [hDy, hTail, hStrict, hSmall]
    · let M := K ∩ g ⁻¹' Iic θ
      have hMClosed : IsClosed M := by
        obtain ⟨A, hA, hEq⟩ := continuousOn_iff_isClosed.mp hg (Iic θ) isClosed_Iic
        change IsClosed (K ∩ g ⁻¹' Iic θ)
        rw [inter_comm, hEq]
        exact hA.inter hClosed
      have hSub : pathComponentIn (Ω ∩ {z | g z < θ}) x ⊆ M := fun z hz =>
        ⟨hΩK (pathComponentIn_subset hz).1, le_of_lt (show g z < θ from (pathComponentIn_subset hz).2)⟩
      have hyM := closure_minimal hSub hMClosed hy
      have hyNorm : ‖y‖ = S := le_antisymm (le_of_not_gt hyNot) hyM.1
      exact (not_lt_of_ge (hBoundary y hyNorm)) (hyM.2.trans_lt hθ)
  let B := max (S + 1) (C / a + 1)
  have hBS : S < B := (lt_add_one S).trans_le (le_max_left _ _)
  obtain ⟨y, hy⟩ := exists_norm_eq Spatial ((hS₀.trans hBS).le)
  have hyΩ : y ∈ Ω := by change S < ‖y‖; rwa [hy]
  have hy₀ : 0 < ‖y‖ := hS₀.trans hyΩ
  have hUpper := (abs_le.mp (hDecay y (hKΩ (hΩK hyΩ)))).2
  have hLower := hCompare y hyΩ
  change 0 ≤ f y - a * (dist y 0)⁻¹ at hLower
  rw [dist_zero_right, ← div_eq_mul_inv] at hLower
  have hSmall : C / ‖y‖ ^ (2 : ℕ) < a / ‖y‖ := by
    have hC' := (div_lt_iff₀ ha).1 ((lt_add_one (C / a)).trans_le
      ((le_max_right (S + 1) (C / a + 1)).trans_eq hy.symm))
    apply (div_lt_div_iff₀ (pow_pos hy₀ _) hy₀).2
    rw [pow_two, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by rwa [mul_comm] at hC') hy₀
  linarith only [hLower, hUpper, hSmall]

end Isomerization
