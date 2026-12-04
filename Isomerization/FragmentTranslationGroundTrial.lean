import Isomerization.FragmentTranslationFormEquiv
import Isomerization.TranslatedCoulombGap

open Function MeasureTheory

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The inverse pullback transports a normalized reference jet to a
normalized admissible trial state at the actual displaced nuclei. -/
theorem groundEnergy_le_fragmentTranslationTransportedTrial {m : Molecule}
    (Y : Configuration m) (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (L : sobolevGraphClosure m.electrons ≃L[ℂ] sobolevGraphClosure m.electrons)
    (hValues : ∀ u, formEmbedding m.electrons (L u) =
      fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding m.electrons u))
    (u : sobolevGraphClosure m.electrons) (hu : ‖formEmbedding m.electrons u‖ = 1) :
    groundEnergy m (fragmentTranslationImageConfiguration r c y Y hF.injective) ≤
      closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective)
        m.electrons (L.symm u) := by
  let Z := fragmentTranslationImageConfiguration r c y Y hF.injective
  have h := congrArg norm (hValues (L.symm u))
  rw [L.apply_symm_apply, LinearIsometry.norm_map, hu] at h
  have hNorm : ‖formEmbedding m.electrons (L.symm u)‖ = 1 := h.symm
  have hMass : closedMass (L.symm u) = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding, hNorm, one_pow]
  change groundEnergy m Z ≤ closedFragmentEnergyForm m Z m.electrons (L.symm u)
  rw [← fragmentGroundEnergy_neutral, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Z _ 0 _ hMass]
  exact closedFragmentTrialEnergy_ge_ground_of_norm_one m Z _ 0 _ hNorm

@[simp] theorem fragmentTranslationMap_zero (r : ℝ) (c : ι → Spatial) :
    fragmentTranslationMap r c (0 : ι → Spatial) = id := by
  funext z
  simp [fragmentTranslationMap]

private theorem fragmentTranslationFermionIsometry_zero (r : ℝ) (c : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c (0 : ι → Spatial)))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c (0 : ι → Spatial) z)
    (u : FermionHilbertL2 n) : fragmentTranslationFermionIsometry r c 0 hF hJ u = u := by
  have hP : fragmentTranslationPositions (n := n) r c (0 : ι → Spatial) = id := by
    funext z i
    simp only [fragmentTranslationPositions, fragmentTranslationMap_zero, id_eq]
  have hJac (x : Positions n) : fragmentTranslationJacobian r c (0 : ι → Spatial) x = 1 := by
    have hId : (ContinuousLinearMap.id ℝ Spatial).det = 1 := LinearMap.det_id
    simp [fragmentTranslationJacobian, fderiv_id, hId]
  apply Subtype.ext
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [fragmentTranslationAmbientPullback_ae r c 0 hF hJ u.val s] with x hx
  change fragmentTranslationAmbientPullback r c 0 hF hJ u.val s x = u.val s x
  rw [hx]
  simp only [fragmentTranslationSpinorPullback, hP, id_eq, hJac, Real.sqrt_one, one_smul]

/-- At zero displacement the normalized trial formed from a ground state
attains the original ground energy. -/
theorem fragmentTranslationTransportedTrial_zero_eq_groundEnergy {m : Molecule}
    (Y : Configuration m) (r : ℝ) (c : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c (0 : ι → Spatial)))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c (0 : ι → Spatial) z)
    (L : sobolevGraphClosure m.electrons ≃L[ℂ] sobolevGraphClosure m.electrons)
    (hValues : ∀ u, formEmbedding m.electrons (L u) =
      fragmentTranslationFermionIsometry r c 0 hF hJ (formEmbedding m.electrons u))
    (u : sobolevGraphClosure m.electrons) (hu : ‖formEmbedding m.electrons u‖ = 1)
    (hGround : u ∈ closedFragmentGroundSpace m Y m.electrons) :
    closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c 0 Y hF.injective)
      m.electrons (L.symm u) = groundEnergy m Y := by
  have hEq (v : sobolevGraphClosure m.electrons) : L v = v := by
    apply formEmbedding_injective m.electrons
    rw [hValues, fragmentTranslationFermionIsometry_zero]
  have hInv : L.symm u = u := (hEq (L.symm u)).symm.trans (L.apply_symm_apply u)
  have hY : fragmentTranslationImageConfiguration r c 0 Y hF.injective = Y := by
    apply Subtype.ext
    funext a
    change fragmentTranslationMap r c 0 (Y.val a) = Y.val a
    rw [fragmentTranslationMap_zero]
    rfl
  have hMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu, one_pow]
  rw [hY, hInv, (mem_closedFragmentGroundSpace_iff_form_eq m Y u).mp hGround, hMass, mul_one,
    fragmentGroundEnergy_neutral]

end Isomerization
