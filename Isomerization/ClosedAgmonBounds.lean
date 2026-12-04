import Isomerization.ClosedExteriorGap
import Isomerization.GroundSpectralGap

noncomputable section

namespace Isomerization

private theorem closedGraph_norm_sq_half_le_shifted (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) : ‖u‖ ^ 2 / 2 ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re :=
  ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1

/-- A positive exterior form margin absorbs the Agmon error in the physical
mass and controls the weighted graph norm. -/
theorem closedAgmon_mass_and_graphNorm_sq_le (m : Molecule) (Y : Configuration m) (n : ℕ)
    (v : sobolevGraphClosure n) {A b g U : ℝ} (hU : fragmentGroundEnergy m Y n ≤ U)
    (hA : 0 ≤ A) (_hb : 0 ≤ b) (hgb : b < g)
    (hExterior : (fragmentGroundEnergy m Y n + g) * closedMass v ≤ closedFragmentEnergyForm m Y n v)
    (hAgmon : closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤
      A + b * closedMass v) :
    closedMass v ≤ A / (g - b) ∧
      ‖v‖ ^ 2 ≤ 2 * (A + max (U + (coulombFormShift m n + 1) + b) 0 * (A / (g - b))) := by
  let E := fragmentGroundEnergy m Y n
  let C := coulombFormShift m n
  let K := max (U + (C + 1) + b) 0
  let W := A / (g - b)
  have hden : 0 < g - b := sub_pos.mpr hgb
  have hW : 0 ≤ W := div_nonneg hA hden.le
  have hK : 0 ≤ K := le_max_right _ _
  have hM : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hm : closedMass v ≤ W := by
    apply (le_div_iff₀ hden).mpr
    linarith only [hExterior, hAgmon]
  refine ⟨hm, ?_⟩
  have hq : (closedShiftedElectronicPair m Y n C v v).re ≤
      closedFragmentEnergyForm m Y n v + (C + 1) * closedMass v := by
    have h := closedFragmentEnergyForm_eq_shifted m Y n C v
    linarith only [h, mul_nonneg (nuclearRepulsion_nonneg m Y) hM]
  have hBound : (closedShiftedElectronicPair m Y n C v v).re ≤ A + K * W := by
    calc
      _ ≤ closedFragmentEnergyForm m Y n v + (C + 1) * closedMass v := hq
      _ ≤ A + (E + (C + 1) + b) * closedMass v := by linarith only [hAgmon]
      _ ≤ A + K * closedMass v := add_le_add_left (mul_le_mul_of_nonneg_right
        ((add_le_add_right (add_le_add_right hU (C + 1)) b).trans (le_max_left _ _)) hM) A
      _ ≤ _ := by
        rw [mul_comm K (closedMass v), mul_comm K W]
        exact add_le_add_left (mul_le_mul hm le_rfl hK hW) A
  have hCoercive := closedGraph_norm_sq_half_le_shifted m Y n v
  change ‖v‖ ^ 2 ≤ 2 * (A + K * W)
  linarith only [hCoercive, hBound]

/-- An upper bound on the physical ground energy controls the unweighted
graph norm of a normalized ground minimizer. -/
theorem closedFragmentGroundMinimizer_graphNorm_sq_le (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u) {U : ℝ}
    (hU : fragmentGroundEnergy m Y n ≤ U) :
    ‖u‖ ^ 2 ≤ 2 * (U + (coulombFormShift m n + 1)) := by
  have h := closedGraph_norm_sq_half_le_shifted m Y n u
  have hE := hu.2
  unfold closedFragmentTrialEnergy at hE
  linarith only [h, hE, hU, nuclearRepulsion_nonneg m Y]

end Isomerization
