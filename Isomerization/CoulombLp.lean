import Isomerization.Coulomb
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The short-distance part of the Coulomb kernel is in L^(3/2) in
three dimensions. Its norm is proportional to the cutoff radius. -/

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

noncomputable section

namespace Isomerization

def nearCoulomb (r : ℝ) : Spatial → ℝ :=
  (ball (0 : Spatial) r).indicator (fun x => ‖x‖⁻¹)

theorem measurable_nearCoulomb (r : ℝ) : Measurable (nearCoulomb r) :=
  (continuous_norm.measurable.inv).indicator measurableSet_ball

theorem nearCoulomb_nonneg (r : ℝ) (x : Spatial) : 0 ≤ nearCoulomb r x :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) _

private def radialCoulombPower (r : ℝ) (t : ℝ) : ℝ :=
  if t < r then t ^ (-(3 / 2 : ℝ)) else 0

private theorem nearCoulomb_power (r : ℝ) (x : Spatial) :
    ‖nearCoulomb r x‖ ^ (3 / 2 : ℝ) = radialCoulombPower r ‖x‖ := by
  rw [Real.norm_of_nonneg (nearCoulomb_nonneg r x)]
  have hball : x ∈ ball (0 : Spatial) r ↔ ‖x‖ < r := by
    simp only [mem_ball, dist_zero_right]
  by_cases h : ‖x‖ < r
  · simpa only [nearCoulomb, indicator_of_mem (hball.mpr h), radialCoulombPower, if_pos h]
      using (Real.rpow_neg_eq_inv_rpow ‖x‖ (3 / 2 : ℝ)).symm
  · simp [nearCoulomb, radialCoulombPower, h, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]

private theorem weightedRadialCoulombPower (r : ℝ) {t : ℝ} (ht : 0 < t) :
    t ^ (Module.finrank ℝ Spatial - 1) • radialCoulombPower r t =
      (Ioo (0 : ℝ) r).indicator (fun y => y ^ (1 / 2 : ℝ)) t := by
  have hdim : Module.finrank ℝ Spatial = 3 := by simp
  rw [hdim]
  change t ^ (2 : ℕ) * radialCoulombPower r t = _
  by_cases h : t < r
  · rw [radialCoulombPower, if_pos h, indicator_of_mem (show t ∈ Ioo 0 r from ⟨ht, h⟩)]
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    norm_num
  · simp [radialCoulombPower, h]

private theorem integrable_weightedRadialCoulombPower {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ Spatial - 1) •
      radialCoulombPower r t) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ => y ^ (1 / 2 : ℝ)) (Ioo 0 r) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by norm_num)
  have hInd := (integrable_indicator_iff measurableSet_Ioo).mpr h
  exact hInd.integrableOn.congr ((ae_restrict_mem measurableSet_Ioi).mono
    (fun _ ht => (weightedRadialCoulombPower r ht).symm))

theorem integrable_nearCoulomb_power {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : Spatial => ‖nearCoulomb r x‖ ^ (3 / 2 : ℝ)) := by
  simp_rw [nearCoulomb_power]
  exact (integrable_fun_norm_addHaar (volume : Measure Spatial)).mpr
    (integrable_weightedRadialCoulombPower hr)

theorem memLp_nearCoulomb {r : ℝ} (hr : 0 < r) :
    MemLp (nearCoulomb r) (3 / 2 : ℝ≥0∞) volume := by
  apply (integrable_norm_rpow_iff (measurable_nearCoulomb r).aestronglyMeasurable
    (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp
  simpa using integrable_nearCoulomb_power hr

theorem integral_nearCoulomb_power {r : ℝ} (hr : 0 < r) :
    (∫ x : Spatial, ‖nearCoulomb r x‖ ^ (3 / 2 : ℝ)) =
      (2 * volume.real (ball (0 : Spatial) 1)) * r ^ (3 / 2 : ℝ) := by
  simp_rw [nearCoulomb_power]
  rw [integral_fun_norm_addHaar (volume : Measure Spatial),
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht => weightedRadialCoulombPower r ht),
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  have hdim : Module.finrank ℝ Spatial = 3 := by simp
  rw [hdim, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (.inl (by norm_num : -1 < (1 / 2 : ℝ)))]
  norm_num [nsmul_eq_mul, smul_eq_mul, Real.zero_rpow]
  ring

/-- On a ball of radius r, raising the inverse-distance kernel to L^(3/2)
and taking the norm yields the radius times an explicit constant. -/
theorem eLpNorm_nearCoulomb {r : ℝ} (hr : 0 < r) :
    eLpNorm (nearCoulomb r) (3 / 2 : ℝ≥0∞) volume =
      (ENNReal.ofReal (2 * volume.real (ball (0 : Spatial) 1))) ^ (2 / 3 : ℝ) *
        ENNReal.ofReal r := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  have hp : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by norm_num
  rw [hp, show 1 / (3 / 2 : ℝ) = 2 / 3 by norm_num]
  have hform : (∫⁻ x : Spatial, ‖nearCoulomb r x‖ₑ ^ (3 / 2 : ℝ)) =
      ∫⁻ x : Spatial, ENNReal.ofReal (‖nearCoulomb r x‖ ^ (3 / 2 : ℝ)) := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
  rw [hform, ← ofReal_integral_eq_lintegral_ofReal (integrable_nearCoulomb_power hr)
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _), integral_nearCoulomb_power hr]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) (by norm_num),
    ← Real.rpow_mul hr.le]
  norm_num

theorem tendsto_eLpNorm_nearCoulomb :
    Tendsto (fun r : ℝ => eLpNorm (nearCoulomb r) (3 / 2 : ℝ≥0∞) volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C := (ENNReal.ofReal (2 * volume.real (ball (0 : Spatial) 1))) ^ (2 / 3 : ℝ)
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have h₀ : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : ContinuousWithinAt ENNReal.ofReal (Ioi (0 : ℝ)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
    change Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal 0)) at hh
    simpa only [ENNReal.ofReal_zero] using hh
  have h : Tendsto (fun r : ℝ => C * ENNReal.ofReal r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h₀ (Or.inr hC)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (eLpNorm_nearCoulomb hr).symm

theorem memLp_nearCoulomb_center {r : ℝ} (hr : 0 < r) (a : Spatial) :
    MemLp (fun x : Spatial => nearCoulomb r (x - a)) (3 / 2 : ℝ≥0∞) volume := by
  simpa only [Function.comp_apply, sub_eq_add_neg] using
    (memLp_nearCoulomb hr).comp_measurePreserving (measurePreserving_add_right volume (-a))

theorem eLpNorm_nearCoulomb_center (r : ℝ) (a : Spatial) :
    eLpNorm (fun x : Spatial => nearCoulomb r (x - a)) (3 / 2 : ℝ≥0∞) volume =
      eLpNorm (nearCoulomb r) (3 / 2 : ℝ≥0∞) volume := by
  simpa only [Function.comp_apply, sub_eq_add_neg] using
    (eLpNorm_comp_measurePreserving (p := (3 / 2 : ℝ≥0∞))
      (measurable_nearCoulomb r).aestronglyMeasurable (measurePreserving_add_right volume (-a)))

/-- The inverse-distance kernel is bounded outside the near-ball part. -/
theorem invDistance_le_nearCoulomb_add_inv {r : ℝ} (hr : 0 < r) (x a : Spatial) :
    invDistance x a ≤ nearCoulomb r (x - a) + r⁻¹ := by
  rw [invDistance, dist_eq_norm]
  by_cases h : ‖x - a‖ < r
  · rw [nearCoulomb, indicator_of_mem (by simpa only [mem_ball, dist_zero_right] using h)]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hr.le)
  · rw [nearCoulomb, indicator_of_notMem (by simpa only [mem_ball, dist_zero_right] using h),
      zero_add]
    exact inv_anti₀ hr (le_of_not_gt h)

/-- One cutoff radius works uniformly for every centre. -/
theorem exists_small_nearCoulomb_cutoff {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Spatial,
      eLpNorm (fun x => nearCoulomb r (x - a)) (3 / 2 : ℝ≥0∞) volume < ε := by
  have hsmall := tendsto_eLpNorm_nearCoulomb.eventually (gt_mem_nhds hε)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hsmall, hr⟩ := (hsmall.and hpos).exists
  exact ⟨r, hr, fun a => (eLpNorm_nearCoulomb_center r a).trans_lt hsmall⟩

end Isomerization
