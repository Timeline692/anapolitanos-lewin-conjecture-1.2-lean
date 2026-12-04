import Isomerization.FragmentTranslationEnergyPolarization

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The quadratic mass of a real perturbation of a mass-orthogonal pair. -/
theorem closedMass_add_smul_real_of_massOrthogonal {n : ℕ} (u v : sobolevGraphClosure n)
    (hOrth : (closedMassPair n u v).re = 0) (t : ℝ) :
    closedMass (u + (t : ℂ) • v) = closedMass u + t ^ 2 * closedMass v := by
  have hOrth' : (closedMassPair n v u).re = 0 := by
    rw [← closedMassPair_hermitian u v]
    exact hOrth
  simp only [closedMass, map_add, map_smul, ContinuousLinearMap.map_smulₛₗ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, Complex.conj_ofReal,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hOrth, hOrth']
  ring

/-- Normalizing a real, mass-orthogonal perturbation of the reference jet
gives its exact transported Rayleigh energy and energy excess. -/
theorem exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u v : sobolevGraphClosure m.electrons),
      closedMass u = 1 → (closedMassPair m.electrons u v).re = 0 → ∀ t : ℝ,
      let J := closedFragmentTranslationEnergyExpectation m Y r c y
      let P := closedFragmentTranslationEnergyPolarization m Y r c y u v
      let N := 1 + t ^ 2 * closedMass v
      let w := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (u + (t : ℂ) • v)
      closedMass w = 1 ∧ J w = (J u + 2 * t * P + t ^ 2 * J v) / N ∧
        J w - J u = (2 * t * P + t ^ 2 * (J v - closedMass v * J u)) / N := by
  obtain ⟨C, hC, hAll⟩ := exists_closedFragmentTranslationEnergyExpectation_real_quadratic (ι := ι)
  refine ⟨C, hC, fun r hr c y hy m Y u v hu hOrth t => ?_⟩
  let J := closedFragmentTranslationEnergyExpectation m Y r c y
  let P := closedFragmentTranslationEnergyPolarization m Y r c y u v
  let N := 1 + t ^ 2 * closedMass v
  let w := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (u + (t : ℂ) • v)
  have hMass : closedMass (u + (t : ℂ) • v) = N := by
    rw [closedMass_add_smul_real_of_massOrthogonal u v hOrth t, hu]
  have hV : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hN : 0 < N := by dsimp only [N]; positivity
  have hInv : (Real.sqrt N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN.le]
  have hNorm : closedMass w = 1 := by
    dsimp only [w]
    rw [closedMass_smul_real, hMass, hInv, inv_mul_cancel₀ hN.ne']
  have hScale (a : ℝ) (x : sobolevGraphClosure m.electrons) : J ((a : ℂ) • x) = a ^ 2 * J x := by
    have h := hAll r hr c y hy m Y x 0 a 0
    change J ((a : ℂ) • x + ((0 : ℝ) : ℂ) • 0) = a ^ 2 * J x +
      2 * a * 0 * closedFragmentTranslationEnergyPolarization m Y r c y x 0 + (0 : ℝ) ^ 2 * J 0 at h
    simpa only [Complex.ofReal_zero, zero_smul, add_zero, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  have hRaw : J (u + (t : ℂ) • v) = J u + 2 * t * P + t ^ 2 * J v := by
    have h := hAll r hr c y hy m Y u v 1 t
    change J (((1 : ℝ) : ℂ) • u + (t : ℂ) • v) = 1 ^ 2 * J u + 2 * 1 * t * P + t ^ 2 * J v at h
    simpa only [Complex.ofReal_one, one_smul, one_pow, one_mul, mul_one] using h
  have hEnergy : J w = (J u + 2 * t * P + t ^ 2 * J v) / N := by
    dsimp only [w]
    rw [hScale, hInv, hRaw, div_eq_mul_inv, mul_comm]
  refine ⟨hNorm, hEnergy, ?_⟩
  change J w - J u = (2 * t * P + t ^ 2 * (J v - closedMass v * J u)) / N
  rw [hEnergy]
  field_simp [hN.ne']
  dsimp only [N]
  ring

end Isomerization
