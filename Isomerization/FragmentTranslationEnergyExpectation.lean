import Isomerization.FragmentTranslationClosedKineticDifferentiation
import Isomerization.FragmentTranslationClosedEnergy
import Isomerization.FragmentTranslationGroundTrial
import Isomerization.ClosedFragmentTranslationCoulombTrace

open Function MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The exact transported energy expectation of a fixed reference state. -/
def closedFragmentTranslationEnergyExpectation (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : ι → Spatial) (u : sobolevGraphClosure m.electrons) : ℝ :=
  closedFragmentTranslationKineticExpectation r c y u +
    closedFragmentTranslationCoulombExpectation m Y r c y u

/-- At each small displacement the fixed-reference expectation is the
energy of a normalized trial, with equality at zero for a ground state. -/
theorem exists_closedFragmentTranslationEnergyExpectation_groundSupport :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      ‖formEmbedding m.electrons u‖ = 1 →
      ∃ hF : Bijective (fragmentTranslationMap r c y),
        groundEnergy m (fragmentTranslationImageConfiguration r c y Y hF.injective) ≤
          closedFragmentTranslationEnergyExpectation m Y r c y u ∧
        (y = 0 → u ∈ closedFragmentGroundSpace m Y m.electrons →
          closedFragmentTranslationEnergyExpectation m Y r c y u = groundEnergy m Y) := by
  obtain ⟨C₁, hC₁, hSmooth⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro r hr c y hy m Y u hu
  have hSmall {D : ℝ} (hD : 0 < D) (hLe : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  obtain ⟨H, hH, _, hInvSmooth, _, hInvLip, hJac⟩ :=
    hSmooth r hr c y (hSmall hC₁ (le_max_left _ _))
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z :=
    hDet r hr c y (hSmall hC₂ (le_max_right _ _))
  choose A hA using hJac
  have hA' : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z := by
    simpa only [hH] using hA
  obtain ⟨L, hValues, hCore⟩ :=
    exists_fragmentTranslationFormEquiv (n := m.electrons) r hr c y H hH hInvSmooth hInvLip hF hJ A hA'
  obtain ⟨B, _hB, hBound⟩ := exists_fderiv_log_fragmentTranslationSingleJacobian_bounded r hr c y hJ
  let v := L.symm u
  let Z := fragmentTranslationImageConfiguration r c y Y hF.injective
  have hEq : closedFragmentEnergyForm m Z m.electrons v =
      closedFragmentTranslationEnergyExpectation m Y r c y u := by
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
  refine ⟨hF, (groundEnergy_le_fragmentTranslationTransportedTrial Y r c y hF hJ L hValues u hu).trans_eq hEq, ?_⟩
  intro hZero hGround
  subst y
  exact hEq.symm.trans
    (fragmentTranslationTransportedTrial_zero_eq_groundEnergy Y r c hF hJ L hValues u hu hGround)

/-- When the labelled nuclei lie in their fragment cores, the image of each
nucleus in this expectation is its rigidly translated position. -/
theorem fragmentTranslationImageConfiguration_eq_add_fragment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hNuclei : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hF : Injective (fragmentTranslationMap r c y)) (j : Fin m.nuclei) :
    (fragmentTranslationImageConfiguration r c y Y hF).val j = Y.val j + y (ν j) :=
  fragmentTranslationMap_eq_on_core r hr c y hSep (ν j) (Y.val j) (hNuclei j)

end Isomerization
