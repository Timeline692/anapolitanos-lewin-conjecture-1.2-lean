import Isomerization.AngularSublevelLift
import Mathlib.Topology.MetricSpace.Pseudo.Defs

open Set Filter Topology

noncomputable section
namespace Isomerization

/-- A negative directional leading term gives a short arc starting at a zero
of the lower-order coefficient. A strictly negative next coefficient remains
negative throughout the same arc. -/
theorem exists_negativeArc_of_directionalLeadingTerm {A : Type*} [TopologicalSpace A]
    (γ : ℝ → A) (hγ : Continuous γ) (H B : A → ℝ) (hB : Continuous B)
    (hH₀ : H (γ 0) = 0) (hB₀ : B (γ 0) < 0) (d : ℕ) {a : ℝ} (ha : a < 0)
    (hJet : Tendsto (fun t : ℝ => H (γ t) / t ^ d) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds a)) :
    ∃ T : ℝ, 0 < T ∧ ∃ p : Path (γ 0) (γ T),
      (∀ t, H (p t) ≤ 0) ∧ H (γ T) < 0 ∧ ∀ t, B (p t) < 0 := by
  have hNearH : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), H (γ t) / t ^ d < 0 :=
    (tendsto_order.mp hJet).2 0 ha
  have hNearH' : ∀ᶠ t : ℝ in nhds (0 : ℝ), t ∈ Ioi 0 → H (γ t) / t ^ d < 0 :=
    eventually_nhdsWithin_iff.mp hNearH
  obtain ⟨εH, hεH, hSmallH⟩ := Metric.eventually_nhds_iff.mp hNearH'
  have hLimitB : Tendsto (fun t : ℝ => B (γ t)) (nhds (0 : ℝ)) (nhds (B (γ 0))) :=
    (hB.comp hγ).continuousAt
  obtain ⟨εB, hεB, hSmallB⟩ := Metric.eventually_nhds_iff.mp ((tendsto_order.mp hLimitB).2 0 hB₀)
  let T := min εH εB / 2
  have hT : 0 < T := half_pos (lt_min hεH hεB)
  have hTH : T < εH := (half_lt_self (lt_min hεH hεB)).trans_le (min_le_left _ _)
  have hTB : T < εB := (half_lt_self (lt_min hεH hεB)).trans_le (min_le_right _ _)
  have hNegH (s : ℝ) (hs : 0 < s) (hsT : s ≤ T) : H (γ s) < 0 := by
    have hdist : dist s 0 < εH := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hs] using hsT.trans_lt hTH
    have h := (div_lt_iff₀ (pow_pos hs d)).mp (hSmallH hdist hs)
    rwa [zero_mul] at h
  have hNegB (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) : B (γ s) < 0 := by
    have hdist : dist s 0 < εB := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hs] using hsT.trans_lt hTB
    exact hSmallB hdist
  let p : Path (γ 0) (γ T) :=
    { toFun := fun t => γ (T * t.val)
      continuous_toFun := hγ.comp (continuous_const.mul continuous_subtype_val)
      source' := by change γ (T * 0) = γ 0; rw [mul_zero]
      target' := by change γ (T * 1) = γ T; rw [mul_one] }
  refine ⟨T, hT, p, ?_, hNegH T hT le_rfl, ?_⟩
  · intro t
    have ht₀ : 0 ≤ T * t.val := mul_nonneg hT.le t.property.1
    have htT : T * t.val ≤ T := mul_le_of_le_one_right hT.le t.property.2
    change H (γ (T * t.val)) ≤ 0
    rcases lt_or_eq_of_le ht₀ with hpos | hzero
    · exact (hNegH _ hpos htT).le
    · rw [← hzero, hH₀]
  · intro t
    exact hNegB _ (mul_nonneg hT.le t.property.1) (mul_le_of_le_one_right hT.le t.property.2)

/-- The next-order negative margin permits a strict physical path even when
the leading coefficient equals zero at some points of the angular arc. -/
theorem exists_joinedIn_lift_of_bufferedLeadingZeroExit
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {L : ℝ}
    (realize : Ici L × A → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (k j : ℕ) {H B : A → ℝ} (hB : Continuous B)
    {a b : A} (p : Path a b) (hH : ∀ t, H (p t) ≤ 0) (hNegB : ∀ t, B (p t) < 0)
    (hBound : ∀ r : Ici L, 1 ≤ r.val → ∀ q,
      r.val ^ k * (E (realize (r, q)) - D) ≤ r.val ^ j * H q + B q + C / r.val) :
    ∃ R : ℝ, max L 1 ≤ R ∧ ∀ (r : Ici L), R ≤ r.val →
      JoinedIn {x | E x < D} (realize (r, a)) (realize (r, b)) := by
  let lift (q : Ici L × unitInterval) : X := realize (q.1, p q.2)
  have hLift : Continuous lift := hRealize.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))
  let arc : Path (0 : unitInterval) 1 :=
    { toFun := id, continuous_toFun := continuous_id, source' := rfl, target' := rfl }
  have hArc : JoinedIn {t | B (p t) < 0} (0 : unitInterval) 1 := ⟨arc, hNegB⟩
  have hPower (r : Ici L) (hr : 1 ≤ r.val) (t : unitInterval) :
      r.val ^ k * (E (lift (r, t)) - D) ≤ B (p t) + C / r.val := by
    have hLead := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (zero_le_one.trans hr) j) (hH t)
    exact (hBound r hr (p t)).trans (by linarith only [hLead])
  obtain ⟨R, hR, hExit⟩ := exists_joinedIn_lift_of_negativePowerBound lift hLift E D C k
    (hB.comp p.continuous) hArc hPower
  refine ⟨R, hR, ?_⟩
  intro r hr
  simpa only [lift, Path.source, Path.target] using hExit r hr

end Isomerization
