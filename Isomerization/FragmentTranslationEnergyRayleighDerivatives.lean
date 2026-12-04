import Isomerization.FragmentTranslationEnergyRayleighSmoothness
import Isomerization.TranslationRayleighSecondVariation

open Filter
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

private theorem twice_fderiv_real_one_eq_deriv_deriv {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    fderiv ℝ (fderiv ℝ f) 0 1 1 = deriv (deriv f) 0 := by
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hComp : HasDerivAt (fun t => fderiv ℝ f t 1) (fderiv ℝ (fderiv ℝ f) 0 1 1) 0 :=
    (ev.hasFDerivAt.comp (0 : ℝ) hD.hasFDerivAt).hasDerivAt
  simp only [fderiv_deriv] at hComp
  exact hComp.deriv.symm

private theorem hasDerivAt_normalizedTranslationRayleigh_real_zero {a b c : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0) (hc : DifferentiableAt ℝ c 0)
    (mix mass : ℝ) :
    HasDerivAt (normalizedTranslationRayleigh a b c (mix • ContinuousLinearMap.id ℝ ℝ) mass)
      (deriv a 0 + 2 * mix * b 0) 0 := by
  let L : ℝ →L[ℝ] ℝ := mix • ContinuousLinearMap.id ℝ ℝ
  have hL : HasDerivAt (fun t => L t) mix 0 := by
    simpa only [L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using
      (hasDerivAt_id (0 : ℝ)).const_mul mix
  have hNum := (ha.hasDerivAt.add ((hL.const_mul 2).fun_mul hb.hasDerivAt)).add
    ((hL.pow 2).fun_mul hc.hasDerivAt)
  have hDen := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hL.pow 2).const_mul mass)
  have hNZ : 1 + mass * (L (0 : ℝ)) ^ 2 ≠ 0 := by simp
  have hQ := hNum.div hDen hNZ
  change HasDerivAt (normalizedTranslationRayleigh a b c L mass) _ 0 at hQ
  convert hQ using 1
  norm_num [Pi.add_apply, Pi.pow_apply]

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2200000 in
/-- Exact first and second variations of the actual normalized two-state
trial on an affine translation line, with linear mixing mix * t and physical
mass measured in the (L^2) embedding. -/
theorem exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh_derivatives (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (Y : Configuration m),
      (∑ i, ‖y i‖) < r / (2 * C) → ∀ (u v : sobolevGraphClosure m.electrons),
      closedMass u = 1 → (closedMassPair m.electrons u v).re = 0 → ∀ mix : ℝ,
      let a (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) u
      let b (t : ℝ) := closedFragmentTranslationEnergyPolarization m Y r c (y + t • h) u v
      let d (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) v
      let F (t : ℝ) :=
        let N := 1 + (mix * t) ^ 2 * closedMass v
        let w := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (u + ((mix * t : ℝ) : ℂ) • v)
        closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) w
      HasDerivAt F (deriv a 0 + 2 * mix * b 0) 0 ∧
        iteratedDeriv 2 F 0 = iteratedDeriv 2 a 0 + 4 * mix * deriv b 0 +
          2 * mix ^ 2 * (d 0 - closedMass v * a 0) := by
  obtain ⟨C₁, hC₁, hLine⟩ := exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  obtain ⟨C₂, hC₂, hPolar⟩ := exists_contDiffOn_closedFragmentTranslationEnergyPolarization_affineLine (ι := ι) m
  obtain ⟨C₃, hC₃, hRayleigh⟩ := exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (ι := ι)
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y h Y hy u v hu hOrth mix => ?_⟩
  let a (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) u
  let b (t : ℝ) := closedFragmentTranslationEnergyPolarization m Y r c (y + t • h) u v
  let d (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) v
  let F (t : ℝ) :=
    let N := 1 + (mix * t) ^ 2 * closedMass v
    let w := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (u + ((mix * t : ℝ) : ℂ) • v)
    closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) w
  let L : ℝ →L[ℝ] ℝ := mix • ContinuousLinearMap.id ℝ ℝ
  let R := normalizedTranslationRayleigh a b d L (closedMass v)
  have hL (t : ℝ) : L t = mix * t := rfl
  have hSmall {D : ℝ} (hD : 0 < D) (hle : D ≤ C) : (∑ i, ‖y i‖) < r / (2 * D) :=
    hy.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hNear {D : ℝ} (hD : 0 < D) (hle : D ≤ C) : fragmentTranslationAffineLineDomain r D y h ∈ 𝓝 (0 : ℝ) := by
    apply (isOpen_fragmentTranslationAffineLineDomain r D y h).mem_nhds
    change (∑ i, ‖(y + (0 : ℝ) • h) i‖) < r / (2 * D)
    simpa only [zero_smul, add_zero] using hSmall hD hle
  have hAt := hNear hC₁ (le_max_left _ _)
  have ha : ContDiffAt ℝ 2 a 0 := (hLine r hr c y h Y u).contDiffAt hAt
  have hd : ContDiffAt ℝ 2 d 0 := (hLine r hr c y h Y v).contDiffAt hAt
  have hb : ContDiffAt ℝ 2 b 0 := (hPolar r hr c y h Y u v).contDiffAt
    (hNear hC₂ ((le_max_left _ _).trans (le_max_right _ _)))
  have hNearR : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ fragmentTranslationAffineLineDomain r C₃ y h :=
    hNear hC₃ ((le_max_right _ _).trans (le_max_right _ _))
  have hEq : F =ᶠ[𝓝 (0 : ℝ)] R := hNearR.mono fun t ht => by
    have hSmall : (∑ i, ‖(y + t • h) i‖) ≤ r / (2 * C₃) :=
      (show (∑ i, ‖(y + t • h) i‖) < r / (2 * C₃) from ht).le
    have hR := (hRayleigh r hr c (y + t • h) hSmall m Y u v hu hOrth (mix * t)).2.1
    change F t = (a t + 2 * (mix * t) * b t + (mix * t) ^ 2 * d t) /
      (1 + (mix * t) ^ 2 * closedMass v) at hR
    simpa only [R, normalizedTranslationRayleigh, hL, mul_comm (closedMass v)] using hR
  have hMass : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hR : ContDiffAt ℝ 2 R 0 := contDiffAt_normalizedTranslationRayleigh ha hb hd L (closedMass v)
  have hFirst : HasDerivAt R (deriv a 0 + 2 * mix * b 0) 0 :=
    hasDerivAt_normalizedTranslationRayleigh_real_zero (ha.differentiableAt (by norm_num))
      (hb.differentiableAt (by norm_num)) (hd.differentiableAt (by norm_num)) mix (closedMass v)
  have hSecond := twice_fderiv_normalizedTranslationRayleigh_zero ha hb hd L hMass (1 : ℝ) (1 : ℝ)
  change fderiv ℝ (fderiv ℝ R) 0 1 1 = _ at hSecond
  rw [twice_fderiv_real_one_eq_deriv_deriv hR, twice_fderiv_real_one_eq_deriv_deriv ha,
    fderiv_deriv, hL, mul_one] at hSecond
  refine ⟨hFirst.congr_of_eventuallyEq hEq, ?_⟩
  change iteratedDeriv 2 F 0 = iteratedDeriv 2 a 0 + 4 * mix * deriv b 0 +
    2 * mix ^ 2 * (d 0 - closedMass v * a 0)
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hEq.deriv.deriv_eq,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one, hSecond]
  ring

end Isomerization
