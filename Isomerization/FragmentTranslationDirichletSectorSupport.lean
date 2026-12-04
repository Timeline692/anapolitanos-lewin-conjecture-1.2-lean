import Isomerization.FragmentTranslationOccupationSector
import Isomerization.FragmentTranslationDirichletRayleigh

open Function Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 700000 in
/-- Rigid movement of an occupation sector preserves the normalized
trial class in the reference representation. Its exact physical trial
energies are the frozen expectations of that fixed class. -/
theorem exists_fragmentTranslation_closedDirichletOccupation_trialEnergies :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ s ≤ r / 8, ∀ (c y : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      ∀ (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) → ∀ q : ElectronAllocation ι m.electrons,
      ∃ Z : Configuration m, (∀ j, Z.val j = Y.val j + y (ν j)) ∧
        dirichletTrialEnergies m Z (clusterOccupationSector s (c + y) q) =
          closedFragmentTranslationEnergyExpectation m Y r c y ''
            {u | u ∈ closedDirichletFormDomain (clusterOccupationSector s c q) ∧ closedMass u = 1} ∧
        ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q), closedMass u = 1 →
          closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + y) q) ≤
            closedFragmentTranslationEnergyExpectation m Y r c y u := by
  obtain ⟨C₁, hC₁, hSmooth⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro r hr s hs c y hy hSep m Y ν hCoreNuc q
  have hSmall {D : ℝ} (hD : 0 < D) (hLe : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  obtain ⟨H, hMap, _, hInvSmooth, _, hInvLip, hJac⟩ :=
    hSmooth r hr c y (hSmall hC₁ (le_max_left _ _))
  have hF : Bijective (fragmentTranslationMap r c y) := hMap ▸ H.bijective
  have hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z :=
    hDet r hr c y (hSmall hC₂ (le_max_right _ _))
  choose D hDeriv using hJac
  have hD : ∀ z, (D z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z := by
    simpa only [hMap] using hDeriv
  obtain ⟨L, hValues, hCore⟩ :=
    exists_fragmentTranslationFormEquiv (n := m.electrons) r hr c y H hMap hInvSmooth hInvLip hF hJ D hD
  obtain ⟨B, _hB, hBound⟩ := exists_fderiv_log_fragmentTranslationSingleJacobian_bounded r hr c y hJ
  let Z := fragmentTranslationImageConfiguration r c y Y hF.injective
  have hEnergy := closedFragmentEnergyForm_eq_fragmentTranslationEnergyExpectation
    m Y r c y H hMap hInvSmooth hInvLip hF hJ (B := B) hBound D hD L hCore hValues
  have hDomain := fragmentTranslationFormEquiv_image_closedDirichletOccupationSector
    hr hs c y hSep H hMap hInvSmooth hJ L hCore q
  have hToReference {u : sobolevGraphClosure m.electrons}
      (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s (c + y) q)) :
      L u ∈ closedDirichletFormDomain (clusterOccupationSector s c q) := by
    change L u ∈ (closedDirichletFormDomain (clusterOccupationSector s c q) : Set (sobolevGraphClosure m.electrons))
    rw [← hDomain]
    exact ⟨u, hu, rfl⟩
  have hFromReference {u : sobolevGraphClosure m.electrons}
      (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q)) :
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector s (c + y) q), L v = u := by
    change u ∈ (closedDirichletFormDomain (clusterOccupationSector s c q) : Set (sobolevGraphClosure m.electrons)) at hu
    rw [← hDomain] at hu
    exact hu
  have hMass (u : sobolevGraphClosure m.electrons) : closedMass (L u) = closedMass u := by
    rw [closedMass_eq_norm_sq_formEmbedding, hValues, LinearIsometry.norm_map,
      ← closedMass_eq_norm_sq_formEmbedding]
  refine ⟨Z, fun j => fragmentTranslationImageConfiguration_eq_add_fragment
    m Y ν r hr c y hSep hCoreNuc hF.injective j, ?_, ?_⟩
  · ext E
    constructor
    · rintro ⟨u, ⟨hu, hNorm⟩, rfl⟩
      exact ⟨L u, ⟨hToReference hu, (hMass u).trans hNorm⟩, (hEnergy u).symm⟩
    · rintro ⟨v, ⟨hv, hNorm⟩, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hFromReference hv
      exact ⟨u, ⟨hu, (hMass u).symm.trans hNorm⟩, hEnergy u⟩
  · intro u hu hNorm
    have hInv : L.symm u ∈ closedDirichletFormDomain (clusterOccupationSector s (c + y) q) := by
      obtain ⟨v, hv, he⟩ := hFromReference hu
      rw [← he, L.symm_apply_apply]
      exact hv
    exact closedDirichletGroundEnergy_le_fragmentTranslationEnergyExpectation m Y r c y hF hJ
      L hValues hEnergy u hNorm hInv

end Isomerization
