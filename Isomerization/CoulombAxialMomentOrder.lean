import Isomerization.ComplexNullCone
import Mathlib.Data.Nat.Find

namespace Isomerization

/-- Among admissible neutral states there is a maximally delayed axial
moment order through degree four. When that order is below five,
every admissible state attaining it has a leading nonzero witness. -/
theorem exists_maximal_axial_moment_order
    {State : Type*} [Nonempty State] (moment : State → (Fin 3 → ℂ) → ℕ → ℂ)
    (hNeutral : ∀ ρ e, e ∈ complexNullCone → moment ρ e 0 = 0) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 5 ∧
      (∃ ρ, ∀ e ∈ complexNullCone, ∀ d < p, moment ρ e d = 0) ∧
      (p < 5 → ∀ ρ, (∀ e ∈ complexNullCone, ∀ d < p, moment ρ e d = 0) →
        ∃ e ∈ complexNullCone, moment ρ e p ≠ 0) := by
  classical
  let eligible (p : ℕ) := ∃ ρ, ∀ e ∈ complexNullCone, ∀ d < p, moment ρ e d = 0
  let p := Nat.findGreatest eligible 5
  have hOne : eligible 1 := by
    obtain ⟨ρ⟩ := ‹Nonempty State›
    refine ⟨ρ, fun e he d hd => ?_⟩
    have hd₀ : d = 0 := by omega
    exact hd₀ ▸ hNeutral ρ e he
  have hp : eligible p := Nat.findGreatest_spec (by decide : 1 ≤ 5) hOne
  refine ⟨p, Nat.le_findGreatest (by decide : 1 ≤ 5) hOne, Nat.findGreatest_le _, hp, ?_⟩
  intro hp₅ ρ hρ
  by_contra! hLeading
  have hNext : eligible (p + 1) := by
    refine ⟨ρ, fun e he d hd => ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hd' | hd'
    · exact hρ e he d hd'
    · exact hd' ▸ hLeading e he
  have hMax : p + 1 ≤ p := Nat.le_findGreatest (by omega : p + 1 ≤ 5) hNext
  omega

end Isomerization
