import Isomerization.ExteriorBallMeanNeutralReturn
import Isomerization.MultiClusterChargedContact
import Isomerization.MultiClusterIonicFarDecay
import Isomerization.MultiClusterIonicPhysicalEscape

open MeasureTheory Set

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 4300000 in
/-- A specified neutral fragment reaches a contact shell along a real
molecular strict sublevel path by rigid transport of the normalized
occupation trial. The exterior cutoff remains valid at the endpoint. -/
theorem neutralOccupationPhysical_reaches_contactShell
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hNeutral : ((nuclearFragment m ν a).electrons : ℝ) - q.val a = 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s θ : ℝ} (hs : 4 * r < s) (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b)) :
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
    let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
    (F 0 < θ ∧ closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h) →
    ∃ (z : Spatial) (W : Configuration m),
      JoinedIn (G ∩ {y | F y < θ}) 0 z ∧
      (∀ b ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)) ∧
      (∃ b ≠ a, dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
  intro F G hCut
  let J := {b : ι // b ≠ a}
  letI : Nonempty J := ⟨⟨(exists_ne a).choose, (exists_ne a).choose_spec⟩⟩
  let centres (b : J) := c b.val - c a
  have hStart (b : J) : s ≤ dist 0 (centres b) := by
    change s ≤ dist 0 (c b.val - c a)
    rw [dist_comm, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hInitial b.val b.property
  have hθ : F 0 < θ := hCut.1
  have hG : G ⊆ ionicShiftExterior c a r := fun _ hz b =>
    (show 2 * r < 4 * r by linarith only [hr]).trans (hz b)
  have hPhys := representativeIonicShiftField_continuousOn_and_localBallMean m Y ν σ a q c hY u
  have hDecay (ε : ℝ) (hε : 0 < ε) : ∃ L, ∀ z : Spatial, L ≤ ‖z‖ → |F z| < ε := by
    obtain ⟨L, _, hL⟩ := abs_representativeIonicShiftField_eventually_lt m Y ν σ a q hσ hr c hc hY u hu hε
    exact ⟨L, hL⟩
  have hTail : ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, B ≤ ‖z‖ → |F z| ≤ C / ‖z‖ ^ (2 : ℕ) :=
    abs_representativeIonicShiftField_le_inv_sq_of_neutral m Y ν σ a q hσ hNeutral hr c hc hY u hu
  obtain ⟨z, hz, hzSep, ⟨b, hb⟩⟩ := strict_component_reaches_contact_shell_of_ballMean_of_inverseSquare
    centres (fun _ => 4 * r) (fun _ => s) (fun _ => by positivity) (fun _ => hs)
    (hPhys.1.mono hG) (fun y hy => hPhys.2 y (hG hy)) hTail hDecay hStart hθ
  obtain ⟨W, hW, hJoined⟩ := joinedIn_of_ionicShiftField_strict_cut m Y ν σ a q hσ hr c hc hY u hu
    (show closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h from hCut.2) hz
  have hDist (k : J) : dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z k.val) =
      dist z (centres k) := by
    simp [ionicMovedCentres, k.property, centres, dist_eq_norm,
      show c a + z - c k.val = z - (c k.val - c a) by abel]
  exact ⟨z, W, hz, fun k hk => (hDist ⟨k, hk⟩).symm ▸ hzSep ⟨k, hk⟩,
    ⟨b.val, b.property, (hDist b).trans hb⟩, hW, hJoined⟩

/-- Every normalized separated occupation trial strictly below the
level admits contact of a specified fragment. The allowed increase
in its field along the displacement path can be arbitrarily small. -/
theorem occupationPhysical_reaches_contactShell_of_strict_trial
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s ε : ℝ} (hs : 4 * r < s) (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b))
    (hTrial : closedFragmentEnergyForm m Y m.electrons u.val < h) (hε : 0 < ε) :
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
    let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
    ∃ (z : Spatial) (W : Configuration m),
      JoinedIn (G ∩ {y | F y < F 0 + ε}) 0 z ∧
      (∀ b ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)) ∧
      (∃ b ≠ a, dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
  intro F G
  let E := closedFragmentEnergyForm m Y m.electrons u.val
  let δ := min ε (h - E)
  let θ := F 0 + δ
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr hTrial)
  have hCut : F 0 < θ ∧ E + (θ - F 0) ≤ h := by
    refine ⟨lt_add_of_pos_right _ hδ, ?_⟩
    have hδ' : δ ≤ h - E := min_le_right _ _
    dsimp only [θ]
    linarith
  have hPath :
      ∃ (z : Spatial) (W : Configuration m),
        JoinedIn (G ∩ {y | F y < θ}) 0 z ∧
        (∀ b ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)) ∧
        (∃ b ≠ a, dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) ∧
        (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
    by_cases hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a = 0
    · exact neutralOccupationPhysical_reaches_contactShell m Y ν σ a q hσ hCharge hr c hc hY u hu hs hInitial hCut
    · exact chargedIonicPhysical_reaches_contactShell m Y ν σ a q hσ hCharge hr c hc hY u hu hs hInitial hCut
  obtain ⟨z, W, hDisplacement, hSep, hTouch, hPlace, hEnergy⟩ := hPath
  have hθε : θ ≤ F 0 + ε := add_le_add_left (min_le_left _ _) _
  exact ⟨z, W, hDisplacement.mono (fun _ hp => ⟨hp.1, hp.2.trans_le hθε⟩),
    hSep, hTouch, hPlace, hEnergy⟩

end Isomerization
