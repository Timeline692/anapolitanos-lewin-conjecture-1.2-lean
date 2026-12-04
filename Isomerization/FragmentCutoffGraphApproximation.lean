import Isomerization.ClusterCutoffProjection

open MeasureTheory Set

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1000000 in
/-- The full graph error of cutting off a normalized ground vector is
controlled by the mass in the exterior of the inner cutoff. -/
theorem clusterInteriorMultiplier_ground_approximation (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [Nonempty ι]
      (m : Molecule) (Y : Configuration m) (c : ι → Spatial) {R : ℝ} (hR : 0 < R)
      (u : sobolevGraphClosure n) (_hu : IsClosedFragmentGroundMinimizer m Y n u),
      let v := clusterInteriorMultiplier c hR u
      let T := closedMassOn (multiClusterExteriorRegion (R / 2) c) u
      let β := max (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0
      ‖formEmbedding n u - formEmbedding n v‖ ^ 2 ≤ T ∧
      (closedFragmentGroundExcessPair m Y n v v).re ≤ (C / R ^ 2) * T ∧
      ‖v - u‖ ^ 2 ≤ 2 * (C / R ^ 2 + β) * T := by
  obtain ⟨C, hC, hGrad⟩ := clusterInteriorCutoff_derivative_sq_sum_le n
  refine ⟨C, hC, ?_⟩
  intro ι _ _ m Y c R hR u hu
  let A := multiClusterExteriorRegion (n := n) (R / 2) c
  let v := clusterInteriorMultiplier c hR u
  let T := closedMassOn A u
  let β := max (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0
  have hA : MeasurableSet A := measurableSet_multiClusterExteriorRegion _ _
  have hNear (x : Positions n) (hx : x ∉ A) : ∀ i, ∃ a, dist (x i) (c a) ≤ R := by
    have hx' : x ∈ multiClusterInteriorRegion R c := hx
    exact fun i => let ⟨j, hj⟩ := (mem_multiClusterInteriorRegion R c x).mp hx' i; ⟨j, hj.le⟩
  have hDiff : closedMass (u - v) ≤ T := by
    unfold v clusterInteriorMultiplier
    exact closedMass_difference_scalarMultiplier_le_massOn A hA
      (clusterInteriorCutoff R c) (clusterInteriorCutoff_smooth R c) _ _ (clusterInteriorCutoff_perm R c)
      (clusterInteriorCutoff_mem_Icc R c)
      (fun x hx => clusterInteriorCutoff_eq_one_of_near hR c x (hNear x hx)) u
  have hPhys : ‖formEmbedding n u - formEmbedding n v‖ ^ 2 ≤ T := by
    rwa [closedMass_eq_norm_sq_formEmbedding, map_sub] at hDiff
  have hExcess : (closedFragmentGroundExcessPair m Y n v v).re ≤ (C / R ^ 2) * T := by
    rw [closedFragmentGroundExcessPair_diag_re]
    unfold v clusterInteriorMultiplier
    exact closedFragmentEnergyForm_scalarMultiplier_sub_le_massOn m Y u hu A hA
      (clusterInteriorCutoff R c) (clusterInteriorCutoff_smooth R c) (div_nonneg hC (sq_nonneg R)) _ _
      (clusterInteriorCutoff_perm R c)
      (fun x hx i j => by rw [clusterInteriorCutoff_fderiv_eq_zero_of_near hR c x (hNear x hx)]; rfl)
      (hGrad hR c)
  have huG : u ∈ closedFragmentGroundSpace m Y n :=
    (mem_closedFragmentGroundSpace m Y n u).mpr (coulombHamiltonian_graph_of_groundMinimizer m Y n u hu.1 hu.2)
  have hShift : (closedShiftedElectronicPair m Y n (coulombFormShift m n) (v - u) (v - u)).re =
      (closedFragmentGroundExcessPair m Y n v v).re +
        (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) * closedMass (v - u) := by
    have h := congrArg Complex.re (closedFragmentGroundExcessPair_sub_ground_self m Y n v u huG)
    rw [closedFragmentGroundExcessPair_diag_re m Y n (v - u),
      closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)] at h
    unfold nuclearEnergyShift
    linarith only [h]
  have hDiff' : closedMass (v - u) ≤ T := by
    rw [closedMass_eq_norm_sq_formEmbedding, map_sub, norm_sub_rev]
    exact hPhys
  have hMass : 0 ≤ closedMass (v - u) := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hβ : 0 ≤ β := le_max_right _ _
  refine ⟨hPhys, hExcess, ?_⟩
  calc
    ‖v - u‖ ^ 2 ≤ 2 * (closedShiftedElectronicPair m Y n (coulombFormShift m n) (v - u) (v - u)).re := by
      have hLower : ‖v - u‖ ^ 2 / 2 ≤
          (closedShiftedElectronicPair m Y n (coulombFormShift m n) (v - u) (v - u)).re :=
        ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y (v - u)).1
      linarith only [hLower]
    _ ≤ 2 * ((C / R ^ 2) * T + β * T) := by
      rw [hShift]
      have hMassUpper := (mul_le_mul_of_nonneg_right (le_max_left
        (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0) hMass).trans
          (mul_le_mul_of_nonneg_left hDiff' hβ)
      linarith only [hExcess, hMassUpper]
    _ = _ := by ring

end Isomerization
