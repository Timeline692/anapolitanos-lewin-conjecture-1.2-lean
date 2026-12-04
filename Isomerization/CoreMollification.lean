import Isomerization.CoreTranslationBound
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Pi

open Filter MeasureTheory Set Metric
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Product mollifiers are smooth on the physical Cartesian product, and
their support is bounded in the configuration-space supremum norm. -/
theorem exists_core_mollifier (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ η : Positions n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ h, 0 ≤ η h) ∧
      (∫ h, η h) = 1 ∧ ∀ h, η h ≠ 0 → ‖h‖ ≤ r := by
  let b : ContDiffBump (0 : Spatial) := ⟨r / 2, r, by positivity, by linarith⟩
  let η (h : Positions n) : ℝ := ∏ i : Fin n, b.normed volume (h i)
  have hs (h : Positions n) (hh : η h ≠ 0) : ‖h‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro i
    have hi : b.normed volume (h i) ≠ 0 := fun hz => hh (Finset.prod_eq_zero (Finset.mem_univ i) hz)
    have hm : h i ∈ Function.support (b.normed volume) := hi
    rw [b.support_normed_eq] at hm
    exact (mem_ball_zero_iff.mp hm).le
  refine ⟨η, ?_, ?_, fun h => Finset.prod_nonneg (fun i _ => b.nonneg_normed (h i)), ?_, hs⟩
  · exact contDiff_prod fun i _ => b.contDiff_normed.comp (contDiff_apply ℝ Spatial i)
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
      (fun h hh => mem_closedBall_zero_iff.mpr (hs h hh))
  · dsimp only [η]
    rw [integral_fintype_prod_volume_eq_pow, b.integral_normed, one_pow]

/-- A positive, normalized compact smoothing kernel of radius `r` approximates
a core function in squared `L²` norm with a bound from its kinetic density. -/
theorem integral_core_mollification_error_sq_le (f : Positions n → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (η : Positions n → ℝ)
    (hη : Continuous η) (hcη : HasCompactSupport η) (hη0 : ∀ h, 0 ≤ η h)
    (hη1 : (∫ h, η h) = 1) {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ h, η h ≠ 0 → ‖h‖ ≤ r) :
    Integrable (fun x => ‖(∫ h, (η h : ℂ) * f (x + h)) - f x‖ ^ 2) ∧
    (∫ x, ‖(∫ h, (η h : ℂ) * f (x + h)) - f x‖ ^ 2) ≤
      ((n : ℝ) * r ^ 2) * (∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ f x (coordinateDirection i j)‖ ^ 2) := by
  let w (h : Positions n) := ENNReal.ofReal (η h)
  let μ : Measure (Positions n) := volume.withDensity w
  have hw : Measurable w := hη.measurable.ennreal_ofReal
  have hwt : ∀ᵐ h ∂(volume : Measure (Positions n)), w h < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  letI : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = volume.withDensity w from rfl, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hn := ae_of_all (volume : Measure (Positions n)) hη0
    have hI : Integrable η volume := hη.integrable_of_hasCompactSupport hcη
    have ht : (∫⁻ x, w x) ≠ ⊤ :=
      ((hasFiniteIntegral_iff_ofReal hn).mp hI.2).ne
    have heq := congrArg ENNReal.ofReal (integral_eq_lintegral_of_nonneg_ae hn hI.aestronglyMeasurable)
    rw [hη1, ENNReal.ofReal_one, ENNReal.ofReal_toReal ht] at heq
    exact heq.symm
  let e (h x : Positions n) := f (x + h) - f x
  let U (h x : Positions n) := ‖e h x‖ ^ 2
  let A : ℝ := ∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ f x (coordinateDirection i j)‖ ^ 2
  let B := ((n : ℝ) * r ^ 2) * A
  have hA : 0 ≤ A := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hshift (h : Positions n) : Integrable (U h) := by
    have hcont : Continuous (e h) := (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
    have hcs : HasCompactSupport (e h) := (hc.comp_homeomorph (Homeomorph.addRight h)).sub hc
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport (hcs.norm.mono fun _ => by simp)
  have hball : ∀ᵐ h ∂μ, ‖h‖ ≤ r := (ae_withDensity_iff hw).mpr (ae_of_all _ fun h hh =>
    hsupp h (fun hz => hh (by simp [w, hz])))
  have hbound : ∀ᵐ h ∂μ, (∫ x, U h x) ≤ B := by
    filter_upwards [hball] with h hh
    exact (integral_norm_sub_add_sq_le f hf hc h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hr).mpr hh) (Nat.cast_nonneg _)) hA)
  have hU : Continuous (fun p : Positions n × Positions n => U p.1 p.2) :=
    ((hf.continuous.comp (continuous_snd.add continuous_fst)).sub
      (hf.continuous.comp continuous_snd)).norm.pow 2
  have hUi : Integrable (fun p : Positions n × Positions n => U p.1 p.2) (μ.prod volume) := by
    apply (integrable_prod_iff hU.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hshift, ?_⟩
    simp only [show ∀ h x, ‖U h x‖ = U h x from fun h x => Real.norm_of_nonneg (sq_nonneg _)]
    apply (integrable_const B).mono' hU.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [hbound] with h hh
    rwa [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg (‖e h x‖))]
  let F (x : Positions n) := ∫ h, (η h : ℂ) * f (x + h)
  have hJ (x : Positions n) : ‖F x - f x‖ ^ 2 ≤ ∫ h, U h x ∂μ := by
    have hce : Continuous (fun h => e h x) :=
      (hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    have hi (G : Positions n → ℂ) (hG : Continuous G) : Integrable G μ := by
      apply (integrable_withDensity_iff_integrable_smul' hw hwt).mpr
      simp only [w, ENNReal.toReal_ofReal (hη0 _)]
      exact (hη.smul hG).integrable_of_hasCompactSupport hcη.smul_right
    have hisq : Integrable (fun h => U h x) μ := by
      apply (integrable_withDensity_iff_integrable_smul' hw hwt).mpr
      simp only [w, ENNReal.toReal_ofReal (hη0 _)]
      exact (hη.smul (hce.norm.pow 2)).integrable_of_hasCompactSupport hcη.smul_right
    have heq : (∫ h, e h x ∂μ) = F x - f x := by
      calc
        _ = (∫ h, f (x + h) ∂μ) - ∫ _, f x ∂μ :=
          integral_sub (hi _ (hf.continuous.comp (continuous_const.add continuous_id))) (integrable_const _)
        _ = _ := by
          rw [integral_withDensity_eq_integral_toReal_smul hw hwt, integral_const]
          simp only [w, ENNReal.toReal_ofReal (hη0 _), Complex.real_smul, measureReal_univ_eq_one,
            one_smul, F]
    rw [← heq]
    exact norm_integral_sq_le_integral_norm_sq (hi _ hce) hisq
  have hF : StronglyMeasurable F :=
    ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul
      (hf.continuous.comp (continuous_fst.add continuous_snd))).stronglyMeasurable.integral_prod_right
  have herror : Integrable (fun x => ‖F x - f x‖ ^ 2) := by
    apply hUi.integral_prod_right.mono' ((hF.sub hf.continuous.stronglyMeasurable).norm.pow _).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖‖F x - f x‖ ^ 2‖ ≤ ∫ h, U h x ∂μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hJ x
  refine ⟨herror, ?_⟩
  calc
    _ ≤ ∫ x, ∫ h, U h x ∂μ := integral_mono herror hUi.integral_prod_right hJ
    _ = ∫ h, (∫ x, U h x) ∂μ := (integral_integral_swap hUi).symm
    _ ≤ ∫ _ : Positions n, B ∂μ := integral_mono_ae hUi.integral_prod_left (integrable_const _) hbound
    _ = B := by simp

/-- A kinetic bound gives one mollifier that approximates every element of
the family to the same prescribed `L²` accuracy. -/
theorem exists_core_mollifier_approximation (f : ℕ → Positions n → ℂ)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hc : ∀ j, HasCompactSupport (f j))
    {T : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ q, (∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ (f q) x (coordinateDirection i j)‖ ^ 2) ≤ T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : Positions n → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      ∀ q, Integrable (fun x => ‖f q x - (∫ h, (η h : ℂ) * f q (x + h))‖ ^ 2) ∧
        (∫ x, ‖f q x - (∫ h, (η h : ℂ) * f q (x + h))‖ ^ 2) < ε ^ 2 := by
  let S : ℝ := (n : ℝ) * T
  let r := ε / (Real.sqrt S + 1)
  have hS : 0 ≤ S := mul_nonneg (Nat.cast_nonneg _) hT
  have hden : 0 < Real.sqrt S + 1 := by positivity
  have hr : 0 < r := div_pos hε hden
  have hlt : Real.sqrt S * r < ε := by
    have h := (div_mul_cancel₀ ε hden.ne')
    change r * (Real.sqrt S + 1) = ε at h
    linarith only [h, hr]
  have hErr : ((n : ℝ) * r ^ 2) * T < ε ^ 2 := by
    have h := (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg S) hr.le) hε.le).mpr hlt
    rw [mul_pow, Real.sq_sqrt hS] at h
    calc
      _ = S * r ^ 2 := by dsimp only [S]; ring
      _ < _ := h
  obtain ⟨η, hη, hηc, hη0, hη1, hSupp⟩ := exists_core_mollifier n hr
  refine ⟨η, hη, hηc, fun q => ?_⟩
  obtain ⟨hi, he⟩ := integral_core_mollification_error_sq_le (f q) (hf q) (hc q) η
    hη.continuous hηc hη0 hη1 hr.le hSupp
  rw [show (fun x => ‖f q x - (∫ h, (η h : ℂ) * f q (x + h))‖ ^ 2) =
    fun x => ‖(∫ h, (η h : ℂ) * f q (x + h)) - f q x‖ ^ 2 from funext fun x => by rw [norm_sub_rev]]
  exact ⟨hi, he.trans_lt ((mul_le_mul_of_nonneg_left (hbound q) (by positivity)).trans_lt hErr)⟩

end Isomerization
