import Isomerization.FragmentTranslationEnergyExpectation

open Function MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2000000 in
/-- At every small displacement the reference expectation is the pullback
of the physical closed energy form by a single linear equivalence. The
same equivalence preserves the physical mass for every state. -/
theorem exists_closedFragmentTranslationEnergyExpectation_formEquiv :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m),
      ∃ (hF : Bijective (fragmentTranslationMap r c y))
        (L : sobolevGraphClosure m.electrons ≃L[ℂ] sobolevGraphClosure m.electrons),
        ∀ u : sobolevGraphClosure m.electrons,
          closedFragmentTranslationEnergyExpectation m Y r c y u =
            closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective)
              m.electrons (L u) ∧ closedMass (L u) = closedMass u := by
  obtain ⟨C₁, hC₁, hSmooth⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy m Y => ?_⟩
  have hSmall {D : ℝ} (hD : 0 < D) (hLe : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  obtain ⟨H, hH, _, hInvSmooth, _, hInvLip, hJac⟩ := hSmooth r hr c y (hSmall hC₁ (le_max_left _ _))
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z :=
    hDet r hr c y (hSmall hC₂ (le_max_right _ _))
  choose A hA using hJac
  have hA' : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z := by
    simpa only [hH] using hA
  obtain ⟨L, hValues, hCore⟩ :=
    exists_fragmentTranslationFormEquiv (n := m.electrons) r hr c y H hH hInvSmooth hInvLip hF hJ A hA'
  obtain ⟨B, _, hBound⟩ := exists_fderiv_log_fragmentTranslationSingleJacobian_bounded r hr c y hJ
  refine ⟨hF, L.symm, fun u => ⟨?_, ?_⟩⟩
  · let v := L.symm u
    apply Eq.symm
    have hE := closedFragmentEnergyForm_fragmentTranslation_pullback Y r c y H hH hInvSmooth hInvLip
      hF hJ (B := B) hBound A hA' L.toContinuousLinearMap hCore hValues v
    have hK := closedKinetic_fragmentTranslation_pullback r c y H hH hInvSmooth hInvLip
      hJ (B := B) hBound A hA' L.toContinuousLinearMap hCore v
    have hM := closedKinetic_fragmentTranslation_eq_integral_metric r c y H hH hInvSmooth hInvLip
      hJ (B := B) hBound A hA' L.toContinuousLinearMap hCore v
    rw [hE, ← hK, hM]
    change (∑ s, ∑ i, ∫ x, fragmentTranslationClosedMetricDensity r c y (L (L.symm u)) s i x) +
        (∑ s, ∫ x, fragmentTranslationCoulombPotential m Y r c y x *
          ‖(L (L.symm u)).val (s, none) x‖ ^ 2) = _
    rw [L.apply_symm_apply]
    rfl
  · have hNorm := congrArg norm (hValues (L.symm u))
    rw [L.apply_symm_apply, LinearIsometry.norm_map] at hNorm
    rw [closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding, hNorm]

private theorem closedFragmentEnergyForm_real_quadratic (m : Molecule) (Y : Configuration m)
    {n : ℕ} (a b : ℝ) (u v : sobolevGraphClosure n) :
    let J := closedFragmentEnergyForm m Y n
    J ((a : ℂ) • u + (b : ℂ) • v) = a ^ 2 * J u +
      2 * a * b * ((J (u + v) - J (u - v)) / 4) + b ^ 2 * J v := by
  dsimp only [closedFragmentEnergyForm]
  simp only [map_add, map_sub, map_smul, ContinuousLinearMap.map_smulₛₗ,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    Complex.conj_ofReal, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The real polarization of the actual transported energy. -/
def closedFragmentTranslationEnergyPolarization (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : ι → Spatial) (u v : sobolevGraphClosure m.electrons) : ℝ :=
  (closedFragmentTranslationEnergyExpectation m Y r c y (u + v) -
    closedFragmentTranslationEnergyExpectation m Y r c y (u - v)) / 4

/-- The actual transported energy is exactly quadratic in real linear
combinations, with the indicated mixed coefficient. -/
theorem exists_closedFragmentTranslationEnergyExpectation_real_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u v : sobolevGraphClosure m.electrons) (a b : ℝ),
        let J := closedFragmentTranslationEnergyExpectation m Y r c y
        J ((a : ℂ) • u + (b : ℂ) • v) = a ^ 2 * J u +
          2 * a * b * closedFragmentTranslationEnergyPolarization m Y r c y u v + b ^ 2 * J v := by
  obtain ⟨C, hC, hAll⟩ := exists_closedFragmentTranslationEnergyExpectation_formEquiv (ι := ι)
  refine ⟨C, hC, fun r hr c y hy m Y u v a b => ?_⟩
  obtain ⟨hF, L, hL⟩ := hAll r hr c y hy m Y
  let Z := fragmentTranslationImageConfiguration r c y Y hF.injective
  have hEq (w : sobolevGraphClosure m.electrons) :
      closedFragmentTranslationEnergyExpectation m Y r c y w = closedFragmentEnergyForm m Z m.electrons (L w) :=
    (hL w).1
  dsimp only [closedFragmentTranslationEnergyPolarization]
  simp only [hEq, map_add, map_sub, map_smul]
  exact closedFragmentEnergyForm_real_quadratic m Z a b (L u) (L v)

end Isomerization
