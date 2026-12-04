import Isomerization.ClosedAgmonIdentity
import Isomerization.ExponentialExteriorTail

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The physical mass of the closed state on a configuration-space region. -/
def closedMassOn (A : Set (Positions n)) (u : sobolevGraphClosure n) : ℝ :=
  ∑ s : Spins n, ∫ x in A, ‖u.val (s, none) x‖ ^ 2

theorem closedMassOn_nonneg (A : Set (Positions n)) (u : sobolevGraphClosure n) :
    0 ≤ closedMassOn A u := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem ofReal_closedMassOn_eq_lintegral (A : Set (Positions n)) (u : sobolevGraphClosure n) :
    ENNReal.ofReal (closedMassOn A u) = ∑ s : Spins n,
      ∫⁻ x in A, ENNReal.ofReal (‖u.val (s, none) x‖ ^ 2) := by
  unfold closedMassOn
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro s _
  exact ofReal_integral_eq_lintegral_ofReal (spinorL2_integrable_norm_sq (u.val (s, none))).integrableOn
    (ae_of_all _ fun _ => sq_nonneg _)

theorem closedMassOn_le_of_jetLIntegral_le (A : Set (Positions n)) (u : sobolevGraphClosure n)
    {M : ℝ} (hM : 0 ≤ M) (h : (∑ j : JetIndex n, ∫⁻ x in A, ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤
      ENNReal.ofReal M) : closedMassOn A u ≤ M := by
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ofReal_closedMassOn_eq_lintegral]
  refine le_trans ?_ h
  simp only [JetIndex, Fintype.sum_prod_type, Fintype.sum_option]
  exact Finset.sum_le_sum fun _ _ => le_self_add

/-- A cutoff equal to one off `A` loses at most the mass in `A`. -/
theorem closedMass_sub_scalarMultiplier_le_massOn (A : Set (Positions n)) (hA : MeasurableSet A)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hOne : ∀ x ∉ A, f x = 1)
    (u : sobolevGraphClosure n) :
    closedMass u - closedMass (scalarMultiplier f hf hB hD hperm u) ≤ closedMassOn A u := by
  rw [closedMass_eq_integral u, closedMass_scalarMultiplier_eq_integral f hf hB hD hperm,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro s _
  let U := u.val (s, none)
  let g (x : Positions n) := ‖U x‖ ^ 2
  have hg : Integrable g := spinorL2_integrable_norm_sq U
  have hfg : Integrable (fun x => f x ^ 2 * g x) := by
    apply hg.mono' ((hf.continuous.aestronglyMeasurable.pow 2).mul
      ((Lp.aestronglyMeasurable U).norm.pow 2))
    refine ae_of_all _ fun x => ?_
    change ‖f x ^ 2 * g x‖ ≤ g x
    have hg0 : 0 ≤ g x := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hg0)]
    exact mul_le_of_le_one_left hg0 (by
      simpa only [one_pow] using pow_le_pow_left₀ (hRange x).1 (hRange x).2 2)
  change (∫ x, g x) - (∫ x, f x ^ 2 * g x) ≤ ∫ x in A, g x
  rw [← integral_sub hg hfg, ← integral_indicator hA]
  refine integral_mono (hg.sub hfg) (hg.indicator hA) fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [indicator_of_notMem hx]
    simp [hOne x hx]

/-- The squared physical norm of the removed part of a cutoff state is
bounded by its mass on the cutoff region. -/
theorem closedMass_difference_scalarMultiplier_le_massOn (A : Set (Positions n)) (hA : MeasurableSet A)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hOne : ∀ x ∉ A, f x = 1)
    (u : sobolevGraphClosure n) :
    closedMass (u - scalarMultiplier f hf hB hD hperm u) ≤ closedMassOn A u := by
  let v := scalarMultiplier f hf hB hD hperm u
  rw [closedMass_eq_integral, closedMassOn]
  apply Finset.sum_le_sum
  intro s _
  let i : JetIndex n := (s, none)
  change (∫ x, ‖(u - v).val i x‖ ^ 2) ≤ ∫ x in A, ‖u.val i x‖ ^ 2
  have hdiff : ((u - v).val i : Positions n → ℂ) =ᵐ[volume] fun x => (1 - f x) • u.val i x := by
    change ((u.val i - v.val i : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_sub (u.val i) (v.val i), scalarMultiplier_mass_ae f hf hB hD hperm u s]
      with x hx hv
    change (u.val i - v.val i : SpinorL2 n) x = u.val i x - v.val i x at hx
    change v.val i x = f x • u.val i x at hv
    rw [hx, hv, sub_smul, one_smul]
  rw [← integral_indicator hA]
  refine integral_mono_ae (spinorL2_integrable_norm_sq ((u - v).val i))
    ((spinorL2_integrable_norm_sq (u.val i)).indicator hA) ?_
  filter_upwards [hdiff] with x hx
  rw [hx]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h, norm_smul, mul_pow, Real.norm_of_nonneg (sub_nonneg.mpr (hRange x).2)]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr (hRange x).2)
        (sub_le_self _ (hRange x).1) 2)
  · rw [indicator_of_notMem h, hOne x h, sub_self, zero_smul, norm_zero]
    simp

/-- The exact ground-state multiplier identity only charges the mass where
the cutoff has a nonzero first derivative. -/
theorem closedFragmentEnergyForm_scalarMultiplier_sub_le_massOn
    (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure n)
    (hu : IsClosedFragmentGroundMinimizer m Y n u)
    (A : Set (Positions n)) (hA : MeasurableSet A) (f : Positions n → ℝ)
    (hf : ContDiff ℝ ∞ f) {B D C : ℝ} (_hC : 0 ≤ C)
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hWhere : ∀ x ∉ A, ∀ i j, fderiv ℝ f x (coordinateDirection i j) = 0)
    (hSum : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ C) :
    let v := scalarMultiplier f hf hB hD hperm u
    closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤ C * closedMassOn A u := by
  dsimp only
  rw [closedFragmentEnergyForm_scalarMultiplier_agmon m Y u hu f hf hB hD hperm, closedMassOn,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  let g (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  have hg : Integrable g := spinorL2_integrable_norm_sq _
  have hi := integrable_closedWeightedGradientDensity f hf hD u s
  change _ ≤ C * ∫ x in A, g x
  rw [← integral_const_mul, ← integral_indicator hA]
  refine integral_mono hi ((hg.const_mul C).indicator hA) fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hSum x) (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    simp [hWhere x hx]

end Isomerization
