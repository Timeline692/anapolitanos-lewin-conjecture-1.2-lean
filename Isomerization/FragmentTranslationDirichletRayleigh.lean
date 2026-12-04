import Isomerization.FragmentTranslationRayleighDefect
import Isomerization.ClusterDirichletDomain

open Function MeasureTheory Set
open scoped ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- For the actual pullback, the frozen expectation of the pulled back
state equals the Coulomb form of the laboratory state. The identity
holds for every closed form-domain vector. -/
theorem closedFragmentEnergyForm_eq_fragmentTranslationEnergyExpectation
    (m : Molecule) (Y : Configuration m) (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (D : Spatial → Spatial ≃L[ℝ] Spatial)
    (hD : ∀ z, (D z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (L : sobolevGraphClosure m.electrons ≃L[ℂ] sobolevGraphClosure m.electrons)
    (hCore : ∀ ψ, L (formCoreToClosure m.electrons ψ) =
      formCoreToClosure m.electrons (fragmentTranslationFormCore r c y H hMap hJ ψ))
    (hValues : ∀ u, formEmbedding m.electrons (L u) =
      fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding m.electrons u))
    (u : sobolevGraphClosure m.electrons) :
    closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective) m.electrons u =
      closedFragmentTranslationEnergyExpectation m Y r c y (L u) := by
  have hE := closedFragmentEnergyForm_fragmentTranslation_pullback Y r c y H hMap hSmooth hLip
    hF hJ hB D hD L.toContinuousLinearMap hCore hValues u
  have hK := closedKinetic_fragmentTranslation_pullback r c y H hMap hSmooth hLip
    hJ hB D hD L.toContinuousLinearMap hCore u
  have hM := closedKinetic_fragmentTranslation_eq_integral_metric r c y H hMap hSmooth hLip
    hJ hB D hD L.toContinuousLinearMap hCore u
  rw [hE, ← hK, hM]
  rfl

/-- A transported closed Dirichlet trial gives an upper support of the
laboratory Dirichlet energy. The trial can vary with displacement,
provided it has mass one at each displacement. -/
theorem closedDirichletGroundEnergy_le_fragmentTranslationEnergyExpectation
    (m : Molecule) (Y : Configuration m) (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (L : sobolevGraphClosure m.electrons ≃L[ℂ] sobolevGraphClosure m.electrons)
    (hValues : ∀ u, formEmbedding m.electrons (L u) =
      fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding m.electrons u))
    (hEnergy : ∀ u,
      closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective) m.electrons u =
        closedFragmentTranslationEnergyExpectation m Y r c y (L u))
    {A : Set (Positions m.electrons)} (u : sobolevGraphClosure m.electrons)
    (hu : closedMass u = 1) (hDomain : L.symm u ∈ closedDirichletFormDomain A) :
    closedDirichletGroundEnergy m (fragmentTranslationImageConfiguration r c y Y hF.injective) A ≤
      closedFragmentTranslationEnergyExpectation m Y r c y u := by
  let v := L.symm u
  have hv : L v = u := L.apply_symm_apply u
  have hPhys := congrArg norm (hValues v)
  rw [hv, LinearIsometry.norm_map] at hPhys
  have hMass : closedMass v = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding, ← hPhys, ← closedMass_eq_norm_sq_formEmbedding, hu]
  have hVariational :=
    (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m
      (fragmentTranslationImageConfiguration r c y Y hF.injective) hDomain (by rw [hMass]; norm_num)).2
  rwa [hMass, div_one, hEnergy v, hv] at hVariational

/-- At zero displacement an actual mass-one minimizer of the reference
Dirichlet domain realizes contact with its Dirichlet ground energy. -/
theorem closedFragmentTranslationEnergyExpectation_zero_eq_dirichletGround
    (m : Molecule) (Y : Configuration m) (r : ℝ) (c : ι → Spatial)
    (A : Set (Positions m.electrons)) (u : sobolevGraphClosure m.electrons)
    (hMin : closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y A) :
    closedFragmentTranslationEnergyExpectation m Y r c 0 u = closedDirichletGroundEnergy m Y A := by
  rw [closedFragmentTranslationEnergyExpectation_zero, hMin]

end Isomerization
