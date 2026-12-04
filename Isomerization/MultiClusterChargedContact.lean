import Isomerization.ExteriorBallMeanNegativeReturn
import Isomerization.MultiClusterIonicFarDecay
import Isomerization.MultiClusterIonicPhysicalEscape

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4000000 in
/-- A normalized trial in a charged occupation has a genuine rigid
contact path for the chosen fragment. The cutoff is explicit so the
contact field retains its strict upper bound at the final layout. -/
theorem chargedIonicPhysical_reaches_contactShell
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s θ : ℝ} (hs : 4 * r < s) (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b))
    (hCut :
      let F := representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
      F 0 < θ ∧ closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h) :
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
    let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
    ∃ (z : Spatial) (W : Configuration m),
      JoinedIn (G ∩ {y | F y < θ}) 0 z ∧
      (∀ b ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)) ∧
      (∃ b ≠ a, dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
  intro F G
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
  have hFarNeg : ∃ L > 0, ∀ z : Spatial, L ≤ ‖z‖ → F z < 0 :=
    representativeIonicShiftField_eventually_far_negative m Y ν σ a q hσ hCharge hr c hc hY u hu
  obtain ⟨z, hz, hzSep, ⟨b, hb⟩⟩ := strict_component_reaches_contact_shell_of_ballMean_far_negative
    centres (fun _ => 4 * r) (fun _ => s) (fun _ => hs)
    (hPhys.1.mono hG) (fun x hx => hPhys.2 x (hG hx)) hDecay hFarNeg hStart hθ
  obtain ⟨W, hW, hJoin⟩ := joinedIn_of_ionicShiftField_strict_cut
    m Y ν σ a q hσ hr c hc hY u hu hCut.2 hz
  have hEq (b : J) : dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b.val) =
      dist z (centres b) := by
    simp [ionicMovedCentres, b.property, centres, dist_eq_norm,
      show c a + z - c b.val = z - (c b.val - c a) by abel]
  exact ⟨z, W, hz,
    fun b hb => (hEq ⟨b, hb⟩).symm ▸ hzSep ⟨b, hb⟩,
    ⟨b.val, b.property, (hEq b).trans hb⟩, hW, hJoin⟩

end Isomerization
