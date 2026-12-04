import Isomerization.Coulomb
import Isomerization.CoulombCutoff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.NormNum

open MeasureTheory Set Metric
open scoped BigOperators NNReal ENNReal

noncomputable section

namespace Isomerization

/-- The square of the uniform spatial Sobolev constant for the pair of
exponents 2 and 6 in dimension three. -/
def coulombSobolevConstant : ℝ :=
  (SNormLESNormFDerivOfEqConst ℂ (volume : Measure Spatial) (2 : ℝ≥0) : ℝ) ^ 2

private theorem spatial_opNorm_sq_le (T : Spatial →L[ℝ] ℂ) :
    ‖T‖ ^ 2 ≤ ∑ k : Fin 3, ‖T (EuclideanSpace.single k 1)‖ ^ 2 := by
  let d (k : Fin 3) := ‖T (EuclideanSpace.single k 1)‖
  let A : ℝ := ∑ k, d k ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg (d k)
  have hbound : ‖T‖ ≤ Real.sqrt A := T.opNorm_le_bound (Real.sqrt_nonneg A) fun z => by
    have hz : ∑ k : Fin 3, z k • EuclideanSpace.single k 1 = z := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
    have h₁ : ‖T z‖ ≤ ∑ k : Fin 3, ‖z k‖ * d k := calc
      ‖T z‖ = ‖∑ k : Fin 3, z k • T (EuclideanSpace.single k 1)‖ := by
        nth_rw 1 [← hz]
        rw [map_sum]
        simp only [map_smul]
      _ ≤ ∑ k : Fin 3, ‖z k‖ * d k := by
        simpa only [norm_smul, d] using
          norm_sum_le Finset.univ (fun k : Fin 3 => z k • T (EuclideanSpace.single k 1))
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 3 => ‖z k‖) d
    have h₃ : ‖T z‖ ^ 2 ≤ ‖z‖ ^ 2 * A := by
      rw [EuclideanSpace.norm_sq_eq]
      exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h₁).trans h₂
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hA, mul_comm]
    exact h₃
  have h := (sq_le_sq₀ (norm_nonneg T) (Real.sqrt_nonneg A)).mpr hbound
  rwa [Real.sq_sqrt hA] at h

private theorem eLpNorm_norm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (u : α → E) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun z => ‖u z‖ ^ (2 : ℕ)) p μ = eLpNorm u (p * 2) μ ^ (2 : ℕ) := by
  simpa only [Real.rpow_two, ENNReal.rpow_two, ENNReal.ofReal_ofNat] using
    eLpNorm_norm_rpow (p := p) (μ := μ) u (q := 2) zero_lt_two

private theorem integral_nonneg_eq_eLpNorm_one {f : Spatial → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hm : AEStronglyMeasurable f) : (∫ z, f z) = (eLpNorm f 1 volume).toReal := by
  rw [eLpNorm_one_eq_lintegral_enorm, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf) hm]
  congr 1
  exact lintegral_congr fun z => by rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hf z)]

private theorem spatial_sobolev_sq {u : Spatial → ℂ} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) :
    (eLpNorm u 6 volume).toReal ^ 2 ≤ coulombSobolevConstant *
      (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) := by
  let D := fderiv ℝ u
  let C := SNormLESNormFDerivOfEqConst ℂ (volume : Measure Spatial) (2 : ℝ≥0)
  have hD : Continuous D := hu.continuous_fderiv (by norm_num)
  have hDS : HasCompactSupport D := hs.fderiv ℝ
  have hDLp : MemLp D 2 volume := hD.memLp_of_hasCompactSupport hDS
  have hSob : eLpNorm u 6 volume ≤ (C : ℝ≥0∞) * eLpNorm D 2 volume := by
    have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Spatial)
      hu hs (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
    simpa only [ENNReal.coe_ofNat] using h
  have hSob' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hDLp.eLpNorm_ne_top) hSob
  have hMon :
      (∫ z, ‖D z‖ ^ 2) ≤ ∫ z, ∑ k : Fin 3, ‖D z (EuclideanSpace.single k 1)‖ ^ 2 := by
    apply integral_mono
    · exact (hD.norm.pow _).integrable_of_hasCompactSupport
        (hDS.norm.mono fun z => by simp)
    · apply integrable_finset_sum
      intro k _
      exact ((hD.clm_apply continuous_const).norm.pow _).integrable_of_hasCompactSupport
        (((hs.fderiv_apply ℝ (EuclideanSpace.single k 1)).norm).mono fun z => by simp [D])
    · exact fun z => spatial_opNorm_sq_le (D z)
  have hNorm : (eLpNorm D 2 volume).toReal ^ 2 = ∫ z, ‖D z‖ ^ 2 := by
    rw [integral_nonneg_eq_eLpNorm_one (fun _ => sq_nonneg _) (hD.norm.pow _).aestronglyMeasurable,
      eLpNorm_norm_sq, one_mul, ENNReal.toReal_pow]
  calc
    _ ≤ ((↑C * eLpNorm D 2 volume : ℝ≥0∞).toReal) ^ 2 :=
      (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hSob'
    _ = coulombSobolevConstant * (∫ z, ‖D z‖ ^ 2) := by
      rw [ENNReal.toReal_mul, mul_pow, hNorm]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hMon (sq_nonneg _)

private theorem potential_form_le_decomposition (B : ℝ) (u : Spatial → ℂ)
    (V k : Spatial → ℝ) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (hV : AEStronglyMeasurable V) (hV0 : ∀ z, 0 ≤ V z)
    (hk : MemLp k (3 / 2 : ℝ≥0∞) volume) (hk0 : ∀ z, 0 ≤ k z)
    (hSplit : ∀ᵐ z : Spatial, V z ≤ k z + B) :
    (∫ z, V z * ‖u z‖ ^ 2) ≤
      (eLpNorm k (3 / 2 : ℝ≥0∞) volume).toReal * coulombSobolevConstant *
        (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
      B * (∫ z, ‖u z‖ ^ 2) := by
  let ρ (z : Spatial) := ‖u z‖ ^ 2
  have hρ : ∀ z, 0 ≤ ρ z := fun z => sq_nonneg _
  have hρC : Continuous ρ := hu.continuous.norm.pow _
  have hρS : HasCompactSupport ρ := hs.norm.mono fun z => by simp [ρ]
  have hρInt : Integrable ρ volume := hρC.integrable_of_hasCompactSupport hρS
  have hρLp : MemLp ρ 3 volume := hρC.memLp_of_hasCompactSupport hρS
  letI : ENNReal.HolderTriple (3 / 2 : ℝ≥0∞) 3 1 := by
    have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by norm_num [Real.holderConjugate_iff]
    simpa only [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 2 by norm_num),
      ENNReal.ofReal_ofNat] using hpq.ennrealOfReal
  have hNearInt : Integrable (fun z => k z * ρ z) :=
    memLp_one_iff_integrable.mp (hρLp.mul' hk)
  have hNearL :=
    eLpNorm_smul_le_mul_eLpNorm (p := (3 / 2 : ℝ≥0∞)) (q := 3) (r := 1)
      hρLp.aestronglyMeasurable hk.aestronglyMeasurable
  have hNearL' := ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top hρLp.eLpNorm_ne_top)
    hNearL
  have hρNorm : (eLpNorm ρ 3 volume).toReal = (eLpNorm u 6 volume).toReal ^ 2 := by
    rw [show eLpNorm ρ 3 volume = eLpNorm u (3 * 2) volume ^ (2 : ℕ) from
      eLpNorm_norm_sq u 3 volume, ENNReal.toReal_pow]
    norm_num
  have hNear : (∫ z, k z * ρ z) ≤
      (eLpNorm k (3 / 2 : ℝ≥0∞) volume).toReal * coulombSobolevConstant *
        (∫ z, ∑ j : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single j 1)‖ ^ 2) := by
    rw [integral_nonneg_eq_eLpNorm_one (fun z => mul_nonneg (hk0 z) (hρ z))
      hNearInt.aestronglyMeasurable]
    rw [mul_assoc]
    refine (show _ ≤ _ from hNearL').trans ?_
    rw [ENNReal.toReal_mul, hρNorm]
    exact mul_le_mul_of_nonneg_left (spatial_sobolev_sq hu hs) ENNReal.toReal_nonneg
  have hFarInt : Integrable (fun z => B * ρ z) := hρInt.const_mul _
  have hIntMajor : Integrable (fun z => k z * ρ z + B * ρ z) := hNearInt.add hFarInt
  have hPointwise : ∀ᵐ z : Spatial, V z * ρ z ≤ k z * ρ z + B * ρ z := by
    filter_upwards [hSplit] with z hz
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hz (hρ z)
  have hInt : Integrable (fun z => V z * ρ z) :=
    hIntMajor.mono' (hV.mul hρInt.aestronglyMeasurable) (hPointwise.mono fun z hz => by
      rw [Real.norm_of_nonneg (mul_nonneg (hV0 z) (hρ z))]
      exact hz)
  calc
    _ ≤ ∫ z, k z * ρ z + B * ρ z := integral_mono_ae hInt hIntMajor hPointwise
    _ = (∫ z, k z * ρ z) + B * (∫ z, ρ z) := by
      rw [integral_add hNearInt hFarInt, integral_const_mul]
    _ ≤ _ := add_le_add_right hNear _

private theorem exists_nearCoulomb_coeff_small {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Spatial,
      (eLpNorm (fun z => nearCoulomb R (z - a)) (3 / 2 : ℝ≥0∞) volume).toReal *
        coulombSobolevConstant ≤ ε := by
  let C₀ := coulombSobolevConstant
  have hC₀ : 0 ≤ C₀ := sq_nonneg _
  have hPos : 0 < C₀ + 1 := add_pos_of_nonneg_of_pos hC₀ zero_lt_one
  let δ := ε / (C₀ + 1)
  have hδ : 0 < δ := div_pos hε hPos
  obtain ⟨R, hR, hSmall⟩ := exists_small_nearCoulomb_cutoff (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨R, hR, ?_⟩
  intro a
  let k (z : Spatial) := nearCoulomb R (z - a)
  have hNorm : (eLpNorm k (3 / 2 : ℝ≥0∞) volume).toReal ≤ δ := by
    simpa only [ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSmall a).le
  calc
    _ ≤ δ * C₀ := mul_le_mul_of_nonneg_right hNorm hC₀
    _ ≤ δ * (C₀ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε := div_mul_cancel₀ ε hPos.ne'

private theorem spatial_kinetic_nonneg (u : Spatial → ℂ) :
    0 ≤ ∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2 :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem aestronglyMeasurable_invDistance (a : Spatial) :
    AEStronglyMeasurable (fun z => invDistance z a) :=
  (continuous_id.dist continuous_const).measurable.inv.aestronglyMeasurable

/-- The Coulomb quadratic form in one spatial coordinate is infinitesimally
bounded by its directional kinetic form, uniformly in the Coulomb centre. -/
theorem coulomb_form_infinitesimal {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Spatial) (u : Spatial → ℂ),
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ z, invDistance z a * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2) := by
  obtain ⟨R, hR, hSmall⟩ := exists_nearCoulomb_coeff_small hε
  refine ⟨R⁻¹, inv_nonneg.mpr hR.le, ?_⟩
  intro a u hu hs
  let k (z : Spatial) := nearCoulomb R (z - a)
  have hForm := potential_form_le_decomposition R⁻¹ u (fun z => invDistance z a) k hu hs
    (aestronglyMeasurable_invDistance a) (fun _ => inv_nonneg.mpr dist_nonneg)
    (memLp_nearCoulomb_center hR a) (fun z => nearCoulomb_nonneg R (z - a))
    (ae_of_all _ fun z => invDistance_le_nearCoulomb_add_inv hR z a)
  exact hForm.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (hSmall a) (spatial_kinetic_nonneg u)) _)

/-- Uniform shift estimate for the spatial form. The kinetic coefficient is
arbitrarily small, while the mass coefficient is linear in the centre distance. -/
theorem coulomb_shift_form_infinitesimal {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a b : Spatial) (u : Spatial → ℂ),
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ z, |invDistance z a - invDistance z b| * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        K * dist a b * (∫ z, ‖u z‖ ^ 2) := by
  obtain ⟨R, hR, hSmall⟩ := exists_nearCoulomb_coeff_small (half_pos hε)
  refine ⟨(R ^ (2 : ℕ))⁻¹, inv_nonneg.mpr (sq_nonneg R), ?_⟩
  intro a b u hu hs
  let ka (z : Spatial) := nearCoulomb R (z - a)
  let kb (z : Spatial) := nearCoulomb R (z - b)
  let V (z : Spatial) := |invDistance z a - invDistance z b|
  have hka : MemLp ka (3 / 2 : ℝ≥0∞) volume := memLp_nearCoulomb_center hR a
  have hkb : MemLp kb (3 / 2 : ℝ≥0∞) volume := memLp_nearCoulomb_center hR b
  have hV : AEStronglyMeasurable V := by
    simpa only [V, Real.norm_eq_abs, Pi.sub_apply] using
      ((aestronglyMeasurable_invDistance a).sub (aestronglyMeasurable_invDistance b)).norm
  have hForm := potential_form_le_decomposition (dist a b / R ^ (2 : ℕ)) u V (ka + kb) hu hs
    hV (fun _ => abs_nonneg _) (hka.add hkb)
    (fun z => add_nonneg (nearCoulomb_nonneg R (z - a)) (nearCoulomb_nonneg R (z - b)))
    (ae_abs_invDistance_sub_le_nearCoulomb hR a b)
  have hExponent : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by finiteness))]
    norm_num
  have hNorm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hka.eLpNorm_ne_top, hkb.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hka.aestronglyMeasurable hkb.aestronglyMeasurable hExponent)
  rw [ENNReal.toReal_add hka.eLpNorm_ne_top hkb.eLpNorm_ne_top] at hNorm
  have hCoeff : (eLpNorm (ka + kb) (3 / 2 : ℝ≥0∞) volume).toReal *
      coulombSobolevConstant ≤ ε := calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hNorm (sq_nonneg _)
    _ ≤ ε := by
      rw [add_mul]
      exact (add_le_add (hSmall a) (hSmall b)).trans_eq (add_halves ε)
  have hLast := add_le_add_right (mul_le_mul_of_nonneg_right hCoeff (spatial_kinetic_nonneg u))
    (dist a b / R ^ (2 : ℕ) * (∫ z, ‖u z‖ ^ 2))
  simpa only [div_eq_mul_inv, mul_comm (dist a b)] using hForm.trans hLast

end Isomerization
