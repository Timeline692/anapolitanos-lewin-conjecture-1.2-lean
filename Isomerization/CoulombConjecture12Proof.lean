import Isomerization.CoulombNeutralContactMarginReduction
import Isomerization.NeutralThreeContactPhysicalMarginLeft
import Isomerization.NeutralThreeFragmentRawReferenceSwap

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 15000 in
set_option maxHeartbeats 12500000 in
/-- Both possible contact labels acquire a uniform Dirichlet margin at
the actual shared nuclear configuration. -/
theorem hasNeutralThreeRawReferenceMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    HasNeutralThreeRawReferenceMargin m ν Q i j k := by
  letI : Nontrivial ι := ⟨⟨i, j, hij⟩⟩
  intro S τ hS hNS hCounts δ₀ hδ₀
  have hSwapCover (a : ι) : a = j ∨ a = i ∨ a = k := by
    rcases hCover a with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨_, hSwapCounts⟩ := closePairRawReference_counts_swap m ν i j S τ (neutralFragmentAllocation m ν) hS hCounts
  obtain ⟨δi, Ri, hδi, hRi, hLeft⟩ :=
    exists_neutralThreeContact_physical_margin_left m ν hν Q hij hik hjk hCover hOpt S τ hNS hCounts δ₀ hδ₀
  obtain ⟨δj, Rj, hδj, hRj, hRight⟩ :=
    exists_neutralThreeContact_physical_margin_left m ν hν Q hij.symm hjk hik hSwapCover hOpt S
      (Bool.not ∘ τ) hNS hSwapCounts δ₀ hδ₀
  refine ⟨min δi δj, max Ri Rj, lt_min hδi hδj, hRi.trans (le_max_left _ _), ?_⟩
  intro z hz b W d hRaw
  have hz₁ : 1 ≤ z := (hRi.trans (le_max_left _ _)).trans hz
  have hPower : 0 ≤ z ^ (6 : ℕ) := pow_nonneg (zero_le_one.trans hz₁) _
  have hMarginI : 2 * min δi δj / z ^ (6 : ℕ) ≤ 2 * δi / z ^ (6 : ℕ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hPower
  have hMarginJ : 2 * min δi δj / z ^ (6 : ℕ) ≤ 2 * δj / z ^ (6 : ℕ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hPower
  have hb : b = i ∨ b = j := hRaw.1
  rcases hb with hbi | hbj
  · subst b
    exact (hLeft z ((le_max_left _ _).trans hz) W d hRaw).trans (sub_le_sub_left hMarginI _)
  · subst b
    have hSwapped := neutralThreeRawReferenceAt_swap m ν Q i j k S τ δ₀ z j W d hRaw
    exact (hRight z ((le_max_right _ _).trans hz) W d hSwapped).trans (sub_le_sub_left hMarginJ _)

/-- Anapolitanos–Lewin Conjecture 1.2 for the original neutral
Coulomb model and its labelled nuclear configurations. -/
theorem conjecture12_proved : conjecture12 := by
  apply conjecture12_of_neutralThreeRawReferenceMargin
  intro ι _ _ m ν hν Q i j k hij hik hjk hCover hOpt
  exact hasNeutralThreeRawReferenceMargin m ν hν Q hij hik hjk hCover hOpt

end Isomerization
