import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators

namespace Isomerization

/-- A finite inverse-power tail is uniformly of order at most one inverse
power after normalization by the leading power. -/
theorem exists_uniform_scaled_inverse_power_tail
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (s : Finset ι) (k : ℕ) (p : ι → ℕ) (A : ι → X → ℝ)
    (J : ℝ → X → ℝ) (F : X → ℝ) (r₀ : ℝ)
    (hPower : ∀ i ∈ s, k < p i) (hA : ∀ i ∈ s, Continuous (A i))
    (hExpansion : ∀ r, r₀ ≤ r → ∀ x,
      J r x = F x / r ^ k + ∑ i ∈ s, A i x / r ^ p i) :
    ∃ C ≥ 0, ∀ r, max r₀ 1 ≤ r → ∀ x, |r ^ k * J r x - F x| ≤ C / r := by
  let B (x : X) := ∑ i ∈ s, |A i x|
  have hContinuous : Continuous B :=
    continuous_finset_sum s (fun i hi => continuous_abs.comp (hA i hi))
  obtain ⟨C, hC⟩ := (isCompact_range hContinuous).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun r hr x => ?_⟩
  have hr₀ : r₀ ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := (le_max_right _ _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le hr₁
  have hNormalize (i : ι) (hi : i ∈ s) :
      r ^ k * (A i x / r ^ p i) = A i x / r ^ (p i - k) := by
    have h : r ^ p i = r ^ k * r ^ (p i - k) := by
      rw [← pow_add, Nat.add_sub_of_le (hPower i hi).le]
    rw [h]
    field_simp
  have hLead : r ^ k * (F x / r ^ k) = F x := by field_simp
  have hNorm : r ^ k * J r x - F x = ∑ i ∈ s, A i x / r ^ (p i - k) := by
    rw [hExpansion r hr₀ x, mul_add, hLead, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl hNormalize
  rw [hNorm]
  calc
    _ ≤ ∑ i ∈ s, |A i x / r ^ (p i - k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ B x / r := by
      dsimp [B]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hExp : 1 ≤ p i - k := by have := hPower i hi; omega
      have hDenom : r ≤ r ^ (p i - k) := by
        simpa only [pow_one] using pow_le_pow_right₀ hr₁ hExp
      rw [abs_div, abs_of_pos (pow_pos hrPos _)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hrPos hDenom
    _ ≤ max C 0 / r := (div_le_div_iff_of_pos_right hrPos).2
      ((hC ⟨x, rfl⟩).trans (le_max_left C 0))

/-- Remove the vanishing coefficients and select the leading term of an
exact finite inverse-power expansion. -/
theorem exists_uniform_scaled_inverse_power_of_vanishing_lower
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [DecidableEq ι]
    (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s) (p : ι → ℕ) (A : ι → X → ℝ)
    (J : ℝ → X → ℝ) (r₀ : ℝ) (hA : ∀ i ∈ s, Continuous (A i))
    (hZero : ∀ i ∈ s, i ≠ i₀ → p i ≤ p i₀ → ∀ x, A i x = 0)
    (hExpansion : ∀ r, r₀ ≤ r → ∀ x, J r x = ∑ i ∈ s, A i x / r ^ p i) :
    ∃ C ≥ 0, ∀ r, max r₀ 1 ≤ r → ∀ x, |r ^ p i₀ * J r x - A i₀ x| ≤ C / r := by
  let tail := (s.erase i₀).filter (fun i => p i₀ < p i)
  refine exists_uniform_scaled_inverse_power_tail tail (p i₀) p A J (A i₀) r₀
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => hA i (Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1)) ?_
  intro r hr x
  rw [hExpansion r hr x, ← Finset.sum_erase_add _ _ hi₀, add_comm]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  by_cases hp : p i₀ < p i
  · rw [if_pos hp]
  · rw [if_neg hp, hZero i (Finset.mem_of_mem_erase hi)
      (Finset.ne_of_mem_erase hi) (le_of_not_gt hp) x, zero_div]

/-- The normalized expansion bounds the unscaled trial from below by every
fixed negative level at all sufficiently large radii. -/
theorem eventually_ge_of_uniform_scaled_inverse_power_bound
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (J : ℝ → X → ℝ) (F : X → ℝ) (hF : Continuous F)
    (k : ℕ) (hk : 1 ≤ k) (C r₀ h : ℝ) (hh : h < 0)
    (hApprox : ∀ r, max r₀ 1 ≤ r → ∀ x, |r ^ k * J r x - F x| ≤ C / r) :
    ∃ R ≥ max r₀ 1, ∀ r, R ≤ r → ∀ x, h ≤ J r x := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_abs.comp hF)).bddAbove
  let R := max (max r₀ 1) ((M + |C|) / (-h))
  refine ⟨R, le_max_left _ _, fun r hr x => ?_⟩
  have hr₀ : max r₀ 1 ≤ r := (le_max_left _ _).trans hr
  have hr₁ : 1 ≤ r := (le_max_right r₀ 1).trans hr₀
  have hrPos : 0 < r := zero_lt_one.trans_le hr₁
  have hC : C / r ≤ |C| :=
    (div_le_div_of_nonneg_right (le_abs_self C) hrPos.le).trans (div_le_self (abs_nonneg C) hr₁)
  have hFMax : |F x| ≤ M := hM ⟨x, rfl⟩
  have hErr := (abs_le.mp (hApprox r hr₀ x)).1
  have hScaledLower : -(M + |C|) ≤ r ^ k * J r x := by
    linarith only [(abs_le.mp hFMax).1, hC, hErr]
  have hThreshold : (M + |C|) / (-h) ≤ r := (le_max_right _ _).trans hr
  have hBound : M + |C| ≤ r * (-h) := (div_le_iff₀ (neg_pos.mpr hh)).1 hThreshold
  have hPow : r ≤ r ^ k := by simpa only [pow_one] using pow_le_pow_right₀ hr₁ hk
  have hProduct : h * r ^ k ≤ -(M + |C|) := by
    calc
      _ ≤ h * r := mul_le_mul_of_nonpos_left hPow hh.le
      _ ≤ _ := by linarith only [hBound]
  exact (mul_le_mul_iff_right₀ (pow_pos hrPos k)).1
    (by simpa only [mul_comm] using hProduct.trans hScaledLower)

end Isomerization
