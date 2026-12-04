import Isomerization.FragmentTranslationEnergyExpectation
import Isomerization.CoulombBounds
import Isomerization.FermionBoundedMultiplier

open Function
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2400000 in
/-- At zero displacement the transported reference expectation is the
original physical closed energy for every form-domain state. -/
theorem closedFragmentTranslationEnergyExpectation_zero (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c : ι → Spatial) (u : sobolevGraphClosure m.electrons) :
    closedFragmentTranslationEnergyExpectation m Y r c 0 u = closedFragmentEnergyForm m Y m.electrons u := by
  let H := Homeomorph.refl Spatial
  have hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c (0 : ι → Spatial) :=
    (fragmentTranslationMap_zero r c).symm
  have hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial) := contDiff_id
  have hLipId : LipschitzWith 1 (id : Spatial → Spatial) := LipschitzWith.id
  have hLip : LipschitzWith 2 H.symm := hLipId.weaken (by norm_num)
  have hDet : (ContinuousLinearMap.id ℝ Spatial).det = 1 := LinearMap.det_id
  have hJOne : fragmentTranslationSingleJacobian r c (0 : ι → Spatial) = fun _ => 1 := by
    funext z
    simp only [fragmentTranslationSingleJacobian, fragmentTranslationMap_zero, fderiv_id, hDet]
  have hJ (z : Spatial) : 0 < fragmentTranslationSingleJacobian r c (0 : ι → Spatial) z := by
    rw [hJOne]
    exact zero_lt_one
  have hLog (z : Spatial) : ‖fderiv ℝ (fun x => Real.log (fragmentTranslationSingleJacobian r c
      (0 : ι → Spatial) x)) z‖ ≤ 0 := by
    simp [hJOne]
  let A (_ : Spatial) := ContinuousLinearEquiv.refl ℝ Spatial
  have hA (z : Spatial) : (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ
      (fragmentTranslationMap r c (0 : ι → Spatial)) z := by
    rw [fragmentTranslationMap_zero, fderiv_id]
    rfl
  have hPos : fragmentTranslationPositions (n := m.electrons) r c (0 : ι → Spatial) = id := by
    funext x i
    simp only [fragmentTranslationPositions, fragmentTranslationMap_zero, id_eq]
  have hJac (x : Positions m.electrons) : fragmentTranslationJacobian r c (0 : ι → Spatial) x = 1 := by
    simp [fragmentTranslationJacobian, fderiv_id, hDet]
  let U := ContinuousLinearMap.id ℂ (sobolevGraphClosure m.electrons)
  have hCore (ψ : FermionFormCore m.electrons) : U (formCoreToClosure m.electrons ψ) =
      formCoreToClosure m.electrons (fragmentTranslationFormCore r c 0 H hMap hJ ψ) := by
    change formCoreToClosure m.electrons ψ =
      formCoreToClosure m.electrons (fragmentTranslationFormCore r c 0 H hMap hJ ψ)
    congr 1
    apply Subtype.ext
    funext s x
    change ψ.val s x = fragmentTranslationSpinorPullback r c 0 ψ.val s x
    simp only [fragmentTranslationSpinorPullback, hPos, id_eq, hJac, Real.sqrt_one, one_smul]
  have hKin := closedKinetic_fragmentTranslation_eq_integral_metric r c 0 H hMap hSmooth hLip hJ
    (B := 0) hLog A hA U hCore u
  change ‖u‖ ^ 2 - closedMass u = closedFragmentTranslationKineticExpectation r c 0 u at hKin
  rw [closedFragmentTranslationEnergyExpectation, ← hKin, closedFragmentEnergyForm_eq_kinetic_add_potential,
    closedGraph_norm_sq_eq_mass_add_derivative_integrals, add_sub_cancel_left]
  simp only [closedFragmentTranslationCoulombExpectation, fragmentTranslationCoulombPotential,
    fragmentTranslationInvDistance, fragmentTranslationMap_zero, id_eq, potential, repulsionSum, one_mul]

/-- The excess over the physical ground energy is bounded uniformly by
the squared graph norm. The nuclear repulsion term occurs in both energies,
so the bound is uniform over all nuclear configurations. -/
theorem exists_closedFragmentEnergyForm_ground_defect_le_graph_sq (m : Molecule) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Configuration m) (v : sobolevGraphClosure m.electrons),
      closedFragmentEnergyForm m Y m.electrons v - closedMass v * groundEnergy m Y ≤ K * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hForm⟩ := closedShiftedElectronicPair_bounds m m.electrons
  obtain ⟨L, hL, hGround⟩ := coulomb_energy_uniform_nuclear_lower m
  refine ⟨2 * C + 2 + L, by positivity, fun Y v => ?_⟩
  have hMassnonneg : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hMassle : closedMass v ≤ ‖v‖ ^ 2 := by
    rw [closedMass_eq_norm_sq_formEmbedding]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_formEmbedding_le v) _
  have hGap : nuclearRepulsion m Y - (C + 1) - groundEnergy m Y ≤ L := by
    linarith only [hGround Y, hC]
  rw [closedFragmentEnergyForm_eq_shifted m Y m.electrons C]
  calc
    _ = (closedShiftedElectronicPair m Y m.electrons C v v).re +
        (nuclearRepulsion m Y - (C + 1) - groundEnergy m Y) * closedMass v := by ring
    _ ≤ (2 * C + 2) * ‖v‖ ^ 2 + L * closedMass v :=
      add_le_add (hForm Y v).2 (mul_le_mul_of_nonneg_right hGap hMassnonneg)
    _ ≤ (2 * C + 2) * ‖v‖ ^ 2 + L * ‖v‖ ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left hMassle hL) _
    _ = (2 * C + 2 + L) * ‖v‖ ^ 2 := by ring

/-- Uniform physical defect bound for the auxiliary states in a fixed
graph ball. The constant is independent of the centres and shapes. -/
theorem exists_closedFragmentTranslationEnergyExpectation_zero_defect_bound (m : Molecule)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y : Configuration m) (r : ℝ) (c : ι → Spatial)
      (v : sobolevGraphClosure m.electrons), ‖v‖ ≤ B →
      closedFragmentTranslationEnergyExpectation m Y r c 0 v - closedMass v * groundEnergy m Y ≤ D := by
  obtain ⟨K, hK, hDefect⟩ := exists_closedFragmentEnergyForm_ground_defect_le_graph_sq m
  refine ⟨K * B ^ 2, by positivity, fun Y r c v hv => ?_⟩
  rw [closedFragmentTranslationEnergyExpectation_zero]
  exact (hDefect Y v).trans
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg v) hB).mpr hv) hK)

end Isomerization
