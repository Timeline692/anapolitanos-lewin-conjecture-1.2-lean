import Isomerization.ExponentialExteriorTail
import Mathlib.Analysis.Complex.Exponential

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem pow_le_scale_mul_exp_sq {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (k : ℕ) :
    t ^ k ≤ ((k.factorial : ℝ) / (2 * a) ^ k) * Real.exp (a * t) ^ 2 := by
  have hA : 0 < 2 * a := by positivity
  have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hbound := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp (2 * a * t) (mul_nonneg hA.le ht) k)
  have hexp : Real.exp (2 * a * t) = Real.exp (a * t) ^ 2 := by
    rw [← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, mul_assoc]
  calc
    _ = (2 * a * t) ^ k / (2 * a) ^ k := by rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hA.ne')]
    _ ≤ (Real.exp (2 * a * t) * (k.factorial : ℝ)) / (2 * a) ^ k :=
      div_le_div_of_nonneg_right hbound (pow_nonneg hA.le _)
    _ = _ := by rw [hexp, mul_div_assoc, mul_comm (Real.exp (a * t) ^ 2)]

theorem farthestClusterDistance_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → Spatial) (x : Positions n) (hn : 0 < n) : 0 ≤ farthestClusterDistance c x hn := by
  let i : Fin n := ⟨0, hn⟩
  have hi : 0 ≤ nearestClusterDistance c (x i) := Finset.le_inf' Finset.univ_nonempty _ fun _ _ => dist_nonneg
  exact hi.trans (Finset.le_sup' (fun j => nearestClusterDistance c (x j)) (Finset.mem_univ i))

/-- Every polynomial moment of an `L²` family is controlled by its
exponential moment at a positive radius rate. -/
theorem lintegral_pow_mul_norm_sq_le_exponentialMoment {α : Type*} [Fintype α]
    (u : α → SpinorL2 n) (w : Positions n → ℝ) (hw : ∀ x, 0 ≤ w x)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (∑ j, ∫⁻ x, ENNReal.ofReal (w x ^ k * ‖u j x‖ ^ 2)) ≤
      ENNReal.ofReal ((k.factorial : ℝ) / (2 * a) ^ k) *
        weightedL2Moment (fun x => Real.exp (a * w x)) u := by
  let C : ℝ := (k.factorial : ℝ) / (2 * a) ^ k
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  unfold weightedL2Moment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (w x ^ k * ‖u j x‖ ^ 2) ≤
    ENNReal.ofReal C * ENNReal.ofReal (Real.exp (a * w x) ^ 2 * ‖u j x‖ ^ 2)
  rw [← ENNReal.ofReal_mul hC, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_scale_mul_exp_sq (hw x) ha k) (sq_nonneg _))

/-- The uniform localization estimate supplies all polynomial moments of
the ground-state values and their closed coordinate derivatives. -/
theorem uniform_ground_polynomial_jet_moments_on_compact {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L M : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ M ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ u : sobolevGraphClosure n,
      IsClosedFragmentGroundMinimizer m Y n u → ∀ k : ℕ,
      (∑ j : JetIndex n, ∫⁻ x, ENNReal.ofReal (farthestClusterDistance c x hn ^ k * ‖u.val j x‖ ^ 2)) ≤
        ENNReal.ofReal (((k.factorial : ℝ) / (2 * a) ^ k) * M) := by
  obtain ⟨a, L, M, ha, hL, hM, hexp⟩ := uniform_ground_exponential_jet_on_compact m ν hn hnZ hK hne
  refine ⟨a, L, M, ha, hL, hM, fun Q hQ Y c hY hsep u hu k => ?_⟩
  have hc : 0 ≤ (k.factorial : ℝ) / (2 * a) ^ k := by positivity
  have h := lintegral_pow_mul_norm_sq_le_exponentialMoment (fun j : JetIndex n => u.val j)
    (fun x => farthestClusterDistance c x hn) (fun x => farthestClusterDistance_nonneg c x hn) ha k
  exact h.trans (by rw [ENNReal.ofReal_mul hc]; exact mul_le_mul_left' (hexp Q hQ Y c hY hsep u hu) _)

end Isomerization
