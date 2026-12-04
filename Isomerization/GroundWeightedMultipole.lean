import Isomerization.GroundDipoleSourceMoments

open MeasureTheory Filter
open scoped ComplexConjugate

noncomputable section
namespace Isomerization

private theorem pow_one_add_le_exponential_sq {a : ℝ} (ha : 0 < a) (d : ℕ) {s : ℝ}
    (hs : 0 ≤ s) :
    (1 + s) ^ d ≤ ((d.factorial : ℝ) / (2 * a) ^ d * Real.exp (2 * a)) * Real.exp (a * s) ^ 2 := by
  have ht : 0 < 2 * a := by positivity
  have hd : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h := (div_le_iff₀ hd).mp
    (Real.pow_div_factorial_le_exp (2 * a * (1 + s)) (by positivity) d)
  have hExp : Real.exp (2 * a * (1 + s)) = Real.exp (2 * a) * Real.exp (a * s) ^ 2 := by
    rw [show 2 * a * (1 + s) = 2 * a + (2 : ℕ) * (a * s) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul]
  calc
    (1 + s) ^ d = (2 * a * (1 + s)) ^ d / (2 * a) ^ d := by
      rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]
    _ ≤ (Real.exp (2 * a * (1 + s)) * (d.factorial : ℝ)) / (2 * a) ^ d :=
      div_le_div_of_nonneg_right h (pow_nonneg ht.le _)
    _ = _ := by rw [hExp]; ring

/-- Real and imaginary mixed matrix elements of a continuous observable
of polynomial growth are integrable for exponentially localized ground
spinors. The constants multiplying the spinors are arbitrary. -/
theorem integrable_ground_weighted_multipole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Molecule) (Y : Configuration m) {n : ℕ} (hn : 0 < n) (hNe : n ≤ m.electrons)
    (u v : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u)
    (hv : IsClosedFragmentGroundMinimizer m Y n v) (s : Spins n) (b c : ℂ)
    (K : Positions n → E) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
    let w (x : Positions n) := conj (b * u.val (s, none) x) * (c * v.val (s, none) x)
    Integrable (fun x => (w x).re • K x) ∧ Integrable (fun x => (w x).im • K x) := by
  obtain ⟨a, ha, hLoc⟩ := exists_ground_exponentialValues_memLp m Y hn hNe
  let U (x : Positions n) := u.val (s, none) x
  let V (x : Positions n) := v.val (s, none) x
  let w (x : Positions n) := conj (b * U x) * (c * V x)
  let U' (x : Positions n) := Real.exp (a * ‖x‖) • U x
  let V' (x : Positions n) := Real.exp (a * ‖x‖) • V x
  have hU : MemLp U' 2 volume := hLoc u hu s
  have hV : MemLp V' 2 volume := hLoc v hv s
  have hProduct : Integrable (fun x => ‖U' x‖ * ‖V' x‖) volume :=
    hU.norm.integrable_mul hV.norm
  let D := C * (((d.factorial : ℝ) / (2 * a) ^ d) * Real.exp (2 * a)) * (‖b‖ * ‖c‖)
  have hDom : Integrable (fun x => D * (‖U' x‖ * ‖V' x‖)) volume := hProduct.const_mul D
  have hMeasU : Measurable U := (Lp.stronglyMeasurable (u.val (s, none))).measurable
  have hMeasV : Measurable V := (Lp.stronglyMeasurable (v.val (s, none))).measurable
  have hw : Measurable w :=
    (continuous_star.measurable.comp (measurable_const.mul hMeasU)).mul (measurable_const.mul hMeasV)
  have hNormW (x : Positions n) : ‖w x‖ = (‖b‖ * ‖c‖) * (‖U x‖ * ‖V x‖) := by
    simp only [w, norm_mul, Complex.norm_conj]
    ring
  have hWeighted (x : Positions n) : ‖U' x‖ * ‖V' x‖ =
      Real.exp (a * ‖x‖) ^ 2 * (‖U x‖ * ‖V x‖) := by
    simp only [U', V', norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    ring
  have hTransfer (J : ℂ → ℝ) (hJ : Continuous J) (hJbound : ∀ z, ‖J z‖ ≤ ‖z‖) :
      Integrable (fun x => J (w x) • K x) := by
    apply hDom.mono' ((hJ.measurable.comp hw).aestronglyMeasurable.smul hK.aestronglyMeasurable)
    filter_upwards with x
    calc
      ‖J (w x) • K x‖ ≤ ‖w x‖ * (C * (1 + ‖x‖) ^ d) := by
        rw [norm_smul]
        exact mul_le_mul (hJbound _) (hGrowth x) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖w x‖ * (C * (((d.factorial : ℝ) / (2 * a) ^ d * Real.exp (2 * a)) *
          Real.exp (a * ‖x‖) ^ 2)) := by
        gcongr
        exact pow_one_add_le_exponential_sq ha d (norm_nonneg x)
      _ = D * (‖U' x‖ * ‖V' x‖) := by rw [hNormW, hWeighted]; dsimp only [D]; ring
  exact ⟨hTransfer Complex.re Complex.continuous_re Complex.abs_re_le_norm,
    hTransfer Complex.im Complex.continuous_im Complex.abs_im_le_norm⟩

end Isomerization
