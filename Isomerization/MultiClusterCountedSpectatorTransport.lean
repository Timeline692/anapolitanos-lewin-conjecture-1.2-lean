import Isomerization.MultiClusterSpectatorMoveBudget
import Isomerization.SpectatorCentreRearrangement

open Set

noncomputable section
namespace Isomerization

/-- Labels outside the specified close pair. -/
abbrev SpectatorOutsidePairIndex {ι : Type*} (a b : ι) := {j : ι // j ≠ a ∧ j ≠ b}

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Retain the core positions and use the prescribed spectator sites. -/
def spectatorCentreLayout (c : ι → Spatial) (a b : ι)
    (x : SpectatorOutsidePairIndex a b → Spatial) (j : ι) : Spatial :=
  if ha : j = a then c a else if hb : j = b then c b else x ⟨j, ha, hb⟩

omit [Fintype ι] in
@[simp] theorem spectatorCentreLayout_left (c : ι → Spatial) (a b : ι)
    (x : SpectatorOutsidePairIndex a b → Spatial) : spectatorCentreLayout c a b x a = c a := by
  simp [spectatorCentreLayout]

omit [Fintype ι] in
@[simp] theorem spectatorCentreLayout_right (c : ι → Spatial) (a b : ι)
    (x : SpectatorOutsidePairIndex a b → Spatial) (hab : a ≠ b) :
    spectatorCentreLayout c a b x b = c b := by
  simp [spectatorCentreLayout, hab.symm]

omit [Fintype ι] in
@[simp] theorem spectatorCentreLayout_spectator (c : ι → Spatial) (a b : ι)
    (x : SpectatorOutsidePairIndex a b → Spatial) (k : SpectatorOutsidePairIndex a b) :
    spectatorCentreLayout c a b x k.val = x k := by
  simp [spectatorCentreLayout, k.property.1, k.property.2]

omit [Fintype ι] in
theorem spectatorCentreLayout_initial (c : ι → Spatial) (a b : ι) :
    spectatorCentreLayout c a b (fun k => c k.val) = c := by
  funext j
  by_cases ha : j = a
  · subst j
    exact spectatorCentreLayout_left _ _ _ _
  by_cases hb : j = b
  · subst j
    exact spectatorCentreLayout_right _ _ _ _ (Ne.symm ha)
  exact spectatorCentreLayout_spectator _ _ _ _ ⟨j, ha, hb⟩

set_option maxHeartbeats 6000000 in
/-- A separated target spectator layout can be reached by a genuine
molecular strict sublevel path. The same normalized correlated
occupation state is transported at each step, while the two core
fragments stay fixed. The effort-independent energy cost is bounded by
`2 * card spectator` times the cost of one displacement. -/
theorem rigidOccupation_spectator_rearrangement_of_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {a b : ι} (hab : a ≠ b) {H : ℝ} (hrH : 4 * r < H) (hPair : dist (c a) (c b) ≤ H)
    (target : SpectatorOutsidePairIndex a b → Spatial)
    (hOldCore : ∀ k : SpectatorOutsidePairIndex a b, 3 * H ≤ dist (c k.val) (c a))
    (hOldPair : Pairwise fun i j : SpectatorOutsidePairIndex a b => 2 * H ≤ dist (c i.val) (c j.val))
    (hTargetCore : ∀ k, 3 * H ≤ dist (target k) (c a))
    (hTargetPair : Pairwise fun i j => 2 * H ≤ dist (target i) (target j))
    {h : ℝ} :
    let cost := (4 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
    let n := 2 * Fintype.card (SpectatorOutsidePairIndex a b)
    let d := spectatorCentreLayout c a b target
    closedFragmentEnergyForm m Y m.electrons u.val + (n : ℝ) * cost < h →
    ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + (d (ν j) - c (ν j))) ∧
      (∀ j, dist (W.val j) (d (ν j)) ≤ r) ∧
      (Pairwise fun i j => 4 * r ≤ dist (d i) (d j)) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r d q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v ≤
          closedFragmentEnergyForm m Y m.electrons u.val + (n : ℝ) * cost := by
  intro cost n d hMargin
  let S := SpectatorOutsidePairIndex a b
  let source : S → Spatial := fun k => c k.val
  let layout := spectatorCentreLayout c a b
  let J := closedFragmentEnergyForm m Y m.electrons u.val
  have hH : 0 < H := (by positivity : 0 < 4 * r).trans hrH
  have hCost : 0 ≤ cost := by dsimp only [cost]; positivity
  let P (s : ℕ × (S → Spatial)) : Prop :=
    let C := layout s.2
    J + (s.1 : ℝ) * cost < h →
    ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + (C (ν j) - c (ν j))) ∧
      (∀ j, dist (W.val j) (C (ν j)) ≤ r) ∧
      (Pairwise fun i j => 4 * r ≤ dist (C i) (C j)) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r C q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v ≤ J + (s.1 : ℝ) * cost
  have hSteps := spectatorCentreMoves_of_separated_layouts (c a) hH source target
    hOldCore hTargetCore hOldPair hTargetPair
  have hAll (s : ℕ × (S → Spatial))
      (hs : Relation.ReflTransGen (CountedSpectatorCentreMove (c a) H) (0, source) s) : P s := by
    induction hs with
    | refl =>
      intro h
      have hSource : layout source = c := spectatorCentreLayout_initial _ _ _
      simp only [hSource, Nat.cast_zero, zero_mul, add_zero] at h ⊢
      obtain ⟨hGround, hRayleigh⟩ := fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh
        m Y u.property (hu.symm ▸ zero_lt_one)
      rw [fragmentGroundEnergy_neutral] at hGround
      rw [hu, div_one] at hRayleigh
      exact ⟨Y, fun j => by simp, hY, hc, JoinedIn.refl (hGround.trans_lt (hRayleigh.trans_lt h)),
        u.val, u.property, hu, le_rfl⟩
    | @tail prev next _ hStep ih =>
      intro hBudget
      obtain ⟨hCount, k, hFix, hPath⟩ := hStep
      have hCountR : (next.1 : ℝ) = (prev.1 : ℝ) + 1 := by exact_mod_cast hCount
      have hStepCost : J + (prev.1 : ℝ) * cost + cost = J + (next.1 : ℝ) * cost := by
        rw [hCountR]
        ring
      have hPrev : J + (prev.1 : ℝ) * cost < h := by
        have hLess : J + (prev.1 : ℝ) * cost ≤ J + (next.1 : ℝ) * cost := by
          rw [← hStepCost]
          exact le_add_of_nonneg_right hCost
        exact hLess.trans_lt hBudget
      obtain ⟨W, hN, hNear, hSep, hJoined, v, hv, hvM, hvE⟩ := ih hPrev
      let C := layout prev.2
      let C' := layout next.2
      let shift := next.2 k - C k.val
      have hLift : JoinedIn {z : Spatial | ∀ j ≠ k.val, H ≤ dist z (C j)} (C k.val) (next.2 k) := by
        have hAt : C k.val = prev.2 k := spectatorCentreLayout_spectator _ _ _ _ _
        rw [hAt]
        refine hPath.mono (fun z hz j hj => ?_)
        by_cases ha : j = a
        · subst j
          have hCore : C a = c a := spectatorCentreLayout_left _ _ _ _
          rw [hCore]
          exact (by linarith only [hH] : H ≤ 2 * H).trans hz.1
        by_cases hb : j = b
        · subst j
          have hCore : C b = c b := spectatorCentreLayout_right _ _ _ _ hab
          rw [hCore]
          exact spectatorCentreMove_path_avoids_close_companion hPair hz.1
        let j' : S := ⟨j, ha, hb⟩
        have hC : C j = prev.2 j' := spectatorCentreLayout_spectator c a b prev.2 j'
        rw [hC]
        exact hz.2 j' (fun h => hj (congrArg Subtype.val h))
      have hShift : ionicMovedCentres C k.val shift = C' := by
        funext j
        by_cases hj : j = k.val
        · subst j
          rw [show C' k.val = next.2 k from spectatorCentreLayout_spectator _ _ _ _ _]
          change C k.val + (if k.val = k.val then shift else 0) = next.2 k
          rw [if_pos rfl]
          change C k.val + (next.2 k - C k.val) = next.2 k
          rw [add_comm, sub_add_cancel]
        simp only [ionicMovedCentres, if_neg hj, add_zero]
        by_cases ha : j = a
        · subst j
          change layout prev.2 a = layout next.2 a
          simp only [layout, spectatorCentreLayout_left]
        by_cases hb : j = b
        · subst j
          change layout prev.2 b = layout next.2 b
          simp only [layout, spectatorCentreLayout_right _ _ _ _ hab]
        let j' : S := ⟨j, ha, hb⟩
        have hC : C j = prev.2 j' := spectatorCentreLayout_spectator c a b prev.2 j'
        have hC' : C' j = next.2 j' := spectatorCentreLayout_spectator c a b next.2 j'
        rw [hC, hC']
        exact (hFix j' (fun h => hj (congrArg Subtype.val h))).symm
      have hEnergy : closedFragmentEnergyForm m W m.electrons v + cost < h := by
        exact (add_le_add_right hvE cost).trans_lt (hStepCost.symm ▸ hBudget)
      obtain ⟨W', hN', hNear', hSep', hJoined', w, hw, hwM, hwE⟩ :=
        rigidOccupation_farCentre_path_of_margin m W ν σ k.val q hσ hr C hSep hNear
          ⟨v, hv⟩ hvM hrH (next.2 k) hLift hEnergy
      change (∀ j, dist (W'.val j) ((ionicMovedCentres C k.val shift) (ν j)) ≤ r) at hNear'
      change (Pairwise fun i j => 4 * r ≤
        dist (ionicMovedCentres C k.val shift i) (ionicMovedCentres C k.val shift j)) at hSep'
      change w ∈ closedDirichletFormDomain (clusterOccupationSector r (ionicMovedCentres C k.val shift) q) at hw
      rw [hShift] at hNear' hSep' hw
      refine ⟨W', ?_, hNear', hSep', hJoined.trans hJoined', w, hw, hwM, ?_⟩
      · intro j
        have hPoint := congrFun hShift (ν j)
        change C (ν j) + (if ν j = k.val then shift else 0) = C' (ν j) at hPoint
        have hNstep : W'.val j = W.val j + (if ν j = k.val then shift else 0) := hN' j
        have hPrevious : W.val j = Y.val j + (C (ν j) - c (ν j)) := hN j
        change W'.val j = Y.val j + (C' (ν j) - c (ν j))
        rw [hNstep, hPrevious, ← hPoint]
        abel
      exact hwE.trans ((add_le_add_right hvE cost).trans_eq hStepCost)
  exact hAll (n, target) hSteps hMargin

end Isomerization
