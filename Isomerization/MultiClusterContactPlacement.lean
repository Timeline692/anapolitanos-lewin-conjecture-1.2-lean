import Isomerization.MultiClusterNeutralContact
import Isomerization.MultiClusterPhysicalShellEntry

open Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- A literal single-fragment shift preserves the prescribed internal
shapes and updates precisely that fragment's centre. -/
theorem fixedShapeCentreLayouts_ionicMoved
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (Y W : Configuration m)
    (c : ι → Spatial) (a : ι) (z : Spatial)
    (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (hW : ∀ j, W.val j = Y.val j + if ν j = a then z else 0) :
    (W, ionicMovedCentres c a z) ∈ fixedShapeCentreLayouts m ν Q := by
  intro j
  apply Subtype.ext
  funext i
  have hOld := congrArg (fun X : Configuration (nuclearFragment m ν j) => X.val i) (hY j)
  change Y.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + c j at hOld
  change W.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + ionicMovedCentres c a z j
  rw [hW, nuclearFragmentEmbedding_label m ν j i, hOld, add_assoc]
  rfl

/-- After the chosen pair reaches distance `s`, all other pairs stay
at distance at least `L - s` from an initially `L`-separated layout. -/
theorem ionicMovedCentres_noncore_dist_ge
    (c : ι → Spatial) {L s : ℝ} (hs : 0 ≤ s)
    (hc : Pairwise fun i j => L ≤ dist (c i) (c j))
    {a b : ι} (hb : b ≠ a) (z : Spatial)
    (hTouch : dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) :
    let d := ionicMovedCentres c a z
    ∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) → L - s ≤ dist (d i) (d j) := by
  intro d
  have hStationary (j : ι) (hja : j ≠ a) : d j = c j := by
    simp only [d, ionicMovedCentres, if_neg hja, add_zero]
  have hMoved (j : ι) (hja : j ≠ a) (hjb : j ≠ b) : L - s ≤ dist (d a) (d j) := by
    have hOld : L ≤ dist (d b) (d j) := by
      rw [hStationary b hb, hStationary j hja]
      exact hc hjb.symm
    have hTri := dist_triangle (d b) (d a) (d j)
    have hNear : dist (d b) (d a) = s := (dist_comm _ _).trans hTouch
    linarith only [hOld, hTri, hNear]
  intro i j hij h₁ h₂
  by_cases hia : i = a
  · subst i
    exact hMoved j hij.symm (fun h => h₁ ⟨rfl, h⟩)
  by_cases hja : j = a
  · subst j
    rw [dist_comm (d i) (d a)]
    exact hMoved i hia (fun h => h₂ ⟨h, rfl⟩)
  rw [hStationary i hia, hStationary j hja]
  exact (sub_le_self _ hs).trans (hc hij)

variable [Fintype ι] [Nontrivial ι]

set_option maxHeartbeats 4500000 in
/-- The neutral contact retains an actual normalized strict occupation
trial at its physical endpoint. -/
theorem neutralOccupationPhysical_reaches_contactShell_with_trial
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hNeutral : ((nuclearFragment m ν a).electrons : ℝ) - q.val a = 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s : ℝ} (hs : 4 * r < s) (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b))
    (hTrial : closedFragmentEnergyForm m Y m.electrons u.val < h) :
    ∃ (b : ι) (z : Spatial) (W : Configuration m), b ≠ a ∧
      (∀ j ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z j)) ∧
      dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r (ionicMovedCentres c a z) q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h := by
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
  let E := closedFragmentEnergyForm m Y m.electrons u.val
  let θ := F 0 + (h - E)
  have hCut : F 0 < θ ∧ E + (θ - F 0) ≤ h :=
    ⟨lt_add_of_pos_right _ (sub_pos.mpr hTrial), by dsimp only [θ]; linarith⟩
  obtain ⟨z, W, hz, hAll, ⟨b, hb, hTouch⟩, hPlace, hPath⟩ :=
    neutralOccupationPhysical_reaches_contactShell m Y ν σ a q hσ hNeutral hr c hc hY u hu hs hInitial hCut
  have hSep (j : ι) (hj : j ≠ a) : 4 * r ≤ dist z (c j - c a) :=
    (hz.target_mem.1 ⟨j, hj⟩).le
  obtain ⟨v, hv, hvM, hvE⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
    m Y W ν σ a q hσ hr c hc hY u z hSep hPlace
  have hF : F z < θ := hz.target_mem.2
  change closedFragmentEnergyForm m W m.electrons v = E + (F z - F 0) at hvE
  refine ⟨b, z, W, hb, hAll, hTouch, hPlace, hPath, v, hv, hvM.trans hu, ?_⟩
  dsimp only [θ] at hF
  linarith only [hvE, hF]

end Isomerization
