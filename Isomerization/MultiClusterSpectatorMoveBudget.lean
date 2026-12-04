import Isomerization.MultiClusterSelectedFieldBudget

open Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private ionicMovedCentres_pairwise from Isomerization.MultiClusterIonicPhysicalEscape in
set_option maxHeartbeats 5000000 in
/-- Moving one far spectator along a geometrically admissible path
carries the original normalized correlated trial, with a uniform
energy cost independent of the length of the displacement path. -/
theorem rigidOccupation_farCentre_path_of_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {H : ℝ} (hrH : 4 * r < H) (target : Spatial)
    (hPath : JoinedIn {z : Spatial | ∀ b ≠ a, H ≤ dist z (c b)} (c a) target)
    {h : ℝ} :
    let cost := (4 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
    let c' := ionicMovedCentres c a (target - c a)
    closedFragmentEnergyForm m Y m.electrons u.val + cost < h →
    ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + if ν j = a then target - c a else 0) ∧
      (∀ j, dist (W.val j) (c' (ν j)) ≤ r) ∧
      (Pairwise fun i j => 4 * r ≤ dist (c' i) (c' j)) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r c' q),
        closedMass v = 1 ∧
        closedFragmentEnergyForm m W m.electrons v ≤ closedFragmentEnergyForm m Y m.electrons u.val + cost := by
  intro cost c' hMargin
  let z := target - c a
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
  let J := closedFragmentEnergyForm m Y m.electrons u.val
  let θ := F 0 + (h - J)
  let B := (2 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
  have hCost : cost = 2 * B := by dsimp only [cost, B]; ring
  let D := {w : Spatial | ∀ b ≠ a, H ≤ dist w (c b - c a)}
  have hDP : JoinedIn D 0 z := by
    have hMap := hPath.map (f := fun w => w - c a) (continuous_id.sub continuous_const)
    simp only [sub_self] at hMap
    refine hMap.mono ?_
    rintro _ ⟨w, hw, rfl⟩ b hb
    simpa only [dist_sub_right] using hw b hb
  have hBound {w : Spatial} (hw : w ∈ D) : |F w| ≤ B := by
    have hwB := abs_representativeIonicShiftField_le_of_stationaryCentre_separation
      m Y ν σ a q hσ hr c hc hY u hrH.le hw
    simpa only [hu, mul_one] using hwB
  have hStart := (abs_le.mp (hBound hDP.source_mem)).1
  have hF : JoinedIn ((labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a)
        (fun _ => 4 * r)) ∩ {w | F w < θ}) 0 z := by
    refine hDP.mono (fun w hw => ⟨fun b => hrH.trans_le (hw b.val b.property), ?_⟩)
    have hUpper := (abs_le.mp (hBound hw)).2
    change F w < F 0 + (h - J)
    change J + cost < h at hMargin
    linarith only [hMargin, hStart, hUpper, hCost]
  have hCut : J + (θ - F 0) ≤ h := by dsimp only [θ]; linarith
  obtain ⟨W, hW, hStrict⟩ := joinedIn_of_ionicShiftField_strict_cut
    m Y ν σ a q hσ hr c hc hY u hu hCut hF
  have hzSep (b : ι) (hb : b ≠ a) : 4 * r ≤ dist z (c b - c a) :=
    hrH.le.trans (hDP.target_mem b hb)
  obtain ⟨v, hv, hvM, hvE⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
    m Y W ν σ a q hσ hr c hc hY u z hzSep hW
  have hNewNuclear (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ r := by
    rw [hW j]
    exact (dist_add_right _ _ _).trans_le (hY j)
  have hNewEnergy : closedFragmentEnergyForm m W m.electrons v ≤ J + cost := by
    change closedFragmentEnergyForm m W m.electrons v = J + (F z - F 0) at hvE
    linarith only [hvE, hCost, hStart, (abs_le.mp (hBound hDP.target_mem)).2]
  exact ⟨W, hW, hNewNuclear, ionicMovedCentres_pairwise c a hc hzSep, hStrict,
    v, hv, hvM.trans hu, hNewEnergy⟩

end Isomerization
