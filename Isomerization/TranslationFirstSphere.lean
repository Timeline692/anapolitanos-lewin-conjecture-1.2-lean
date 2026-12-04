import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Path

open Set

namespace Isomerization

/-- Stop a path at its first meeting with the target sphere. All points of
the stopped path are inside the closed ball and belong to the original path. -/
theorem path_truncate_at_first_sphere {V : Type*} [NormedAddCommGroup V]
    {a b : V} (path : Path a b) {ρ : ℝ} (ha : ‖a‖ < ρ) (hb : ρ ≤ ‖b‖) :
    ∃ z, ‖z‖ = ρ ∧ ∃ stopped : Path a z,
      (∀ t, ‖stopped t‖ ≤ ρ) ∧ range stopped ⊆ range path ∧
      ∀ t : unitInterval, (t : ℝ) < 1 → ‖stopped t‖ < ρ := by
  let radius (t : ℝ) := ‖path.extend t‖
  let S := Icc (0 : ℝ) 1 ∩ {t | ρ ≤ radius t}
  have hRadius : Continuous radius := continuous_norm.comp path.continuous_extend
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hRadius)
  have hS1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by
    change ρ ≤ radius 1
    simpa only [radius, path.extend_one] using hb⟩
  obtain ⟨T, hT, hMin⟩ := hs.exists_isMinOn ⟨1, hS1⟩ continuous_id.continuousOn
  have hT0 : 0 ≤ T := hT.1.1
  have hT1 : T ≤ 1 := hT.1.2
  have ha0 : radius 0 < ρ := by simpa only [radius, path.extend_zero] using ha
  obtain ⟨t, ht, hAt⟩ := intermediate_value_Icc hT0 hRadius.continuousOn ⟨ha0.le, hT.2⟩
  have hTime : T ≤ t := hMin ⟨⟨ht.1, ht.2.trans hT1⟩, hAt.ge⟩
  have heq : radius T = ρ := (congrArg radius (le_antisymm hTime ht.2)).trans hAt
  have hTPos : 0 < T := by
    by_contra! h
    have hZero := le_antisymm h hT0
    rw [hZero] at heq
    exact ha0.ne heq
  have hBefore (s : ℝ) (hs0 : 0 ≤ s) (hsT : s < T) : radius s < ρ := by
    by_contra! hHigh
    exact hsT.not_ge (hMin ⟨⟨hs0, hsT.le.trans hT1⟩, hHigh⟩)
  let stopped : Path a (path.extend T) :=
    { toFun := fun t => path.extend ((t : ℝ) * T)
      continuous_toFun := path.continuous_extend.comp (continuous_subtype_val.mul continuous_const)
      source' := by simp
      target' := by simp }
  have hTimeLe (t : unitInterval) : (t : ℝ) * T ≤ T := mul_le_of_le_one_left hT0 t.property.2
  refine ⟨path.extend T, heq, stopped, ?_, ?_, ?_⟩
  · intro u
    change radius ((u : ℝ) * T) ≤ ρ
    rcases (hTimeLe u).lt_or_eq with hLt | hEq
    · exact (hBefore _ (mul_nonneg u.property.1 hT0) hLt).le
    · rw [hEq, heq]
  · rintro x ⟨t, rfl⟩
    rw [← path.extend_range]
    exact mem_range_self ((t : ℝ) * T)
  · intro t ht
    exact hBefore _ (mul_nonneg t.property.1 hT0) (mul_lt_of_lt_one_left hTPos ht)

end Isomerization
