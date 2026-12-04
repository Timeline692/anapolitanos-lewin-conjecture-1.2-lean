import Isomerization.FineOccupationRawTrialTransport
import Isomerization.MultiClusterNeutralContact

open MeasureTheory Set
open scoped BigOperators ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

open private ionicMovedCentres_pairwise integrable_ionicMovedField_weight
  from Isomerization.MultiClusterIonicPhysicalEscape in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 11000000 in
/-- A normalized smooth fine-cell representative reaches actual neutral
contact. Its literal coordinate shift still has strictly sublevel raw
energy at that same nuclear configuration. -/
theorem neutralFineOccupation_rawTrial_reaches_first_contact
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hNeutral : ((nuclearFragment m ν a).electrons : ℝ) - q.val a = 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    {h s : ℝ} (hs : 4 * r < s) (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b))
    (v : Spinor m.electrons) (hv : ∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t)) (hMass : mass v = 1)
    (hSupp : ∀ t x, v t x ≠ 0 → x ∈ clusterAssignmentCell r c σ)
    (hAnti : ∀ p : Equiv.Perm (Fin m.electrons), σ ∘ p = σ → ∀ t x,
      v (t ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v t x)
    (hTrial : unnormalizedFragmentEnergyForm m Y m.electrons v < h) :
    ∃ (b : ι) (z : Spatial) (W : Configuration m), b ≠ a ∧
      (∀ j ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z j)) ∧
      dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      unnormalizedFragmentEnergyForm m W m.electrons
        (fun t x => v t (x - assignmentCentreDisplacement σ c (ionicMovedCentres c a z))) < h := by
  obtain ⟨u₀, hu₀, huM, huE, hRep⟩ := exists_fineOccupation_normalized_rawTrial m Y hr c hc q σ hσ
    v hv hMass hSupp hAnti
  let u : closedDirichletFormDomain (clusterOccupationSector r c q) := ⟨u₀, hu₀⟩
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
  let E := closedFragmentEnergyForm m Y m.electrons u.val
  let θ := F 0 + (h - E)
  have hE : E < h := huE.trans_lt hTrial
  have hCut : F 0 < θ ∧ E + (θ - F 0) ≤ h :=
    ⟨lt_add_of_pos_right _ (sub_pos.mpr hE), by dsimp only [θ]; linarith⟩
  obtain ⟨z, W, hz, hAll, ⟨b, hb, hTouch⟩, hPlace, hPath⟩ :=
    neutralOccupationPhysical_reaches_contactShell m Y ν σ a q hσ hNeutral hr c hc hY u huM hs hInitial hCut
  let c' := ionicMovedCentres c a z
  have hSep (j : ι) (hj : j ≠ a) : 4 * r ≤ dist z (c j - c a) := (hz.target_mem.1 ⟨j, hj⟩).le
  have hc' : Pairwise fun i j => 4 * r ≤ dist (c' i) (c' j) := ionicMovedCentres_pairwise c a hc hSep
  have hWS (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ r := by
    rw [hPlace j]
    exact (dist_add_right _ _ _).trans_le (hY j)
  have hSep₀ (j : ι) (hj : j ≠ a) : 4 * r ≤ dist (0 : Spatial) (c j - c a) := by
    rw [dist_comm, dist_zero_right, ← dist_eq_norm]
    exact hc hj
  have hc₀ := ionicMovedCentres_pairwise c a hc hSep₀
  have hY₀ : ∀ j, Y.val j = Y.val j + if ν j = a then (0 : Spatial) else 0 := by simp
  have hYS₀ : ∀ j, dist (Y.val j) (ionicMovedCentres c a 0 (ν j)) ≤ r := by
    simpa only [ionicMovedCentres, ite_self, add_zero] using hY
  let A := occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)
  let P (x : Positions m.electrons) := assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a
  let Q (x : Positions m.electrons) := assignedFragmentCoulombField m Y ν σ x a
  have hInt₁ (t : Spins m.electrons) : Integrable (fun x => P x * ‖A t x‖ ^ 2) :=
    integrable_ionicMovedField_weight m W ν σ hr c a z hc' hWS q u t
  have hInt₀ (t : Spins m.electrons) : Integrable (fun x => Q x * ‖A t x‖ ^ 2) := by
    simpa only [Q, A, ite_self, ← Pi.zero_def, add_zero] using
      integrable_ionicMovedField_weight m Y ν σ hr c a 0 hc₀ hYS₀ q u t
  have hF₁ := representativeIonicShiftField_eq_physical_expectation m Y W ν σ a q hr c hY u z hSep hPlace
  have hF₀ := representativeIonicShiftField_eq_physical_expectation m Y Y ν σ a q hr c hY u 0 hSep₀ hY₀
  change F z = (occupationAssignmentCellCount q : ℝ) * ∑ t, ∫ x, P x * ‖A t x‖ ^ 2 at hF₁
  dsimp only at hF₀
  simp only [ite_self, ← Pi.zero_def, add_zero] at hF₀
  change F 0 = (occupationAssignmentCellCount q : ℝ) * ∑ t, ∫ x, Q x * ‖A t x‖ ^ 2 at hF₀
  let T := rigidOccupationClosedTransport hr hc hc' q σ hσ
  have hChange := rigidOccupationClosedTransport_energy_sub_eq_oneFieldExpectation hr c a z hc q σ hσ
    m ν Y W hPlace hY u hc'
  change closedFragmentEnergyForm m W m.electrons (T u).val - E =
    (occupationAssignmentCellCount q : ℝ) * ∑ t, ∫ x, (P x - Q x) * ‖A t x‖ ^ 2 at hChange
  have hSplit (t : Spins m.electrons) :
      (∫ x, (P x - Q x) * ‖A t x‖ ^ 2) = (∫ x, P x * ‖A t x‖ ^ 2) - ∫ x, Q x * ‖A t x‖ ^ 2 := by
    simpa only [sub_mul] using integral_sub (hInt₁ t) (hInt₀ t)
  simp_rw [hSplit, Finset.sum_sub_distrib, mul_sub, ← hF₁, ← hF₀] at hChange
  have hRaw := rigidOccupationClosedTransport_energy_eq_shiftedRaw m W hr c c' hc hc' q σ hσ
    v hv hMass hSupp hAnti u hRep
  change closedFragmentEnergyForm m W m.electrons (T u).val = _ at hRaw
  have hEnd : F z < θ := hz.target_mem.2
  refine ⟨b, z, W, hb, hAll, hTouch, hPlace, hPath, ?_⟩
  rw [← hRaw]
  dsimp only [θ] at hEnd
  linarith only [hChange, hEnd]

end Isomerization
