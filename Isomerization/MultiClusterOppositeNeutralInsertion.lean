import Isomerization.MultiClusterCountedSpectatorTransport
import Isomerization.MultiClusterOppositeNeutralRayTransport
import Isomerization.OppositeNeutralRayIsolation

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- In a neutral allocation, any charged fragment has an opposite
partner outside a specified neutral companion. -/
theorem exists_opposite_charge_outside_neutral_companion
    (m : Molecule) (ν : Fin m.nuclei → ι) (q : ElectronAllocation ι m.electrons)
    (a b : ι) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    Q a ≠ 0 → Q b = 0 → ∃ k, k ≠ a ∧ k ≠ b ∧ Q k * Q a ≤ -1 := by
  intro Q ha hb
  have hQ : ∑ j, Q j = 0 := by
    simp only [Q, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_nuclearFragment_electrons m ν,
      q.property, sub_self]
  have hOpp : ∃ k, Q k * Q a < 0 := by
    by_contra! h
    have hs : (∑ j, Q j * Q a) = 0 := by rw [← Finset.sum_mul, hQ, zero_mul]
    have hle : Q a * Q a ≤ ∑ j, Q j * Q a :=
      Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ a)
    rw [hs, ← pow_two] at hle
    exact (sq_pos_of_ne_zero ha).not_ge hle
  obtain ⟨k, hk⟩ := hOpp
  have hka : k ≠ a := by
    rintro rfl
    exact (mul_self_nonneg (Q k)).not_gt hk
  have hkb : k ≠ b := by
    rintro rfl
    simp [hb] at hk
  let qa : ℤ := ((nuclearFragment m ν a).electrons : ℤ) - q.val a
  let qk : ℤ := ((nuclearFragment m ν k).electrons : ℤ) - q.val k
  have hInt : qk * qa < 0 := by
    dsimp only [Q] at hk
    dsimp only [qa, qk]
    exact_mod_cast hk
  have hOne : qk * qa ≤ -1 := by omega
  refine ⟨k, hka, hkb, ?_⟩
  dsimp only [Q]
  dsimp only [qa, qk] at hOne
  exact_mod_cast hOne

set_option maxHeartbeats 6000000 in
/-- Starting with a buffered charged-neutral core, the original
correlated occupation trial can reach a configuration with an
opposite-charge pair at the prescribed smaller separation. -/
theorem rigidOccupation_insert_opposite_of_chargedNeutral_margin_with_separation
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (v : closedDirichletFormDomain (clusterOccupationSector r c q)) (hv : closedMass v.val = 1)
    {a b : ι} (hab : a ≠ b)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    (hNeutral : ((nuclearFragment m ν b).electrons : ℝ) - q.val b = 0)
    {s H : ℝ} (hrs : 4 * r < s) (hrH : 4 * r < H) (hsH : s ≤ 3 * H)
    (hScale : 16 * r * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ s)
    (hPair : dist (c a) (c b) ≤ H)
    (hOldCore : ∀ k : SpectatorOutsidePairIndex a b, 3 * H ≤ dist (c k.val) (c a))
    (hOldPair : Pairwise fun i j : SpectatorOutsidePairIndex a b => 2 * H ≤ dist (c i.val) (c j.val))
    {h : ℝ} :
    let cost := (4 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
    let n := 2 * Fintype.card (SpectatorOutsidePairIndex a b)
    closedFragmentEnergyForm m Y m.electrons v.val + ((n : ℝ) + 1) * cost < h →
    ∃ (k : ι) (W : Configuration m) (d : ι → Spatial),
      k ≠ a ∧ k ≠ b ∧
      (((nuclearFragment m ν k).electrons : ℝ) - q.val k) *
        (((nuclearFragment m ν a).electrons : ℝ) - q.val a) ≤ -1 ∧
      d a = c a ∧ d b = c b ∧ dist (d k) (d a) = s ∧ dist (d k) (d b) = s + dist (c a) (c b) ∧
      (∀ j, j ≠ k → j ≠ a → j ≠ b → H ≤ dist (d k) (d j)) ∧
      (∀ j, W.val j = Y.val j + (d (ν j) - c (ν j))) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      (∀ i j, i ≠ j → ¬ (i = a ∧ j = k) → ¬ (i = k ∧ j = a) →
        min H (dist (c a) (c b)) ≤ dist (d i) (d j)) ∧
      ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector r d q),
        closedMass w = 1 ∧ closedFragmentEnergyForm m W m.electrons w ≤
          closedFragmentEnergyForm m Y m.electrons v.val + ((n : ℝ) + 1) * cost - 1 / (2 * s) := by
  intro cost n hMargin
  let J := closedFragmentEnergyForm m Y m.electrons v.val
  obtain ⟨k, hka, hkb, hOpp⟩ := exists_opposite_charge_outside_neutral_companion m ν q a b hCharge hNeutral
  let K : SpectatorOutsidePairIndex a b := ⟨k, hka, hkb⟩
  have hH : 0 < H := (by positivity : 0 < 4 * r).trans hrH
  have hs : 0 < s := (by positivity : 0 < 4 * r).trans hrs
  have hCore : c a ≠ c b := dist_pos.mp ((by positivity : 0 < 4 * r).trans_le (hc hab))
  have hCost : 0 ≤ cost := by dsimp only [cost]; positivity
  have hBudget : J + (n : ℝ) * cost < h := by
    have hle : (n : ℝ) * cost ≤ ((n : ℝ) + 1) * cost :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hCost
    exact (add_le_add_left hle J).trans_lt hMargin
  obtain ⟨target, hStart, hTargetCore, hTargetPair, hTargetFar⟩ :=
    exists_spectatorLayout_for_oppositeNeutralReferenceRay hCore hH K
  let C := spectatorCentreLayout c a b target
  obtain ⟨U, hU, hUNear, hUSep, hUPath, v', hv', hv'M, hv'E⟩ :=
    rigidOccupation_spectator_rearrangement_of_margin m Y ν σ q hσ hr c hc hY v hv
      hab hrH hPair target hOldCore hOldPair hTargetCore hTargetPair hBudget
  have hCa : C a = c a := spectatorCentreLayout_left _ _ _ _
  have hCb : C b = c b := spectatorCentreLayout_right _ _ _ _ hab
  have hCk : C k = oppositeNeutralReferenceRay (C a) (C b) (3 * H) := by
    rw [hCa, hCb, show C k = target K from spectatorCentreLayout_spectator c a b target K]
    exact hStart
  have hFar (j : ι) (hjk : j ≠ k) (hja : j ≠ a) (hjb : j ≠ b) (t : ℝ) (ht : 0 ≤ t) :
      H ≤ dist (oppositeNeutralReferenceRay (C a) (C b) t) (C j) := by
    let L : SpectatorOutsidePairIndex a b := ⟨j, hja, hjb⟩
    rw [hCa, hCb, show C j = target L from spectatorCentreLayout_spectator c a b target L]
    exact hTargetFar L (fun h => hjk (congrArg Subtype.val h)) t ht
  have hBudget' : closedFragmentEnergyForm m U m.electrons v' + cost < h := by
    change closedFragmentEnergyForm m U m.electrons v' ≤ J + (n : ℝ) * cost at hv'E
    have hle := add_le_add_right hv'E cost
    change J + ((n : ℝ) + 1) * cost < h at hMargin
    exact hle.trans_lt (by linarith only [hMargin, add_mul (n : ℝ) 1 cost, one_mul cost])
  let z := oppositeNeutralReferenceRay (C a) (C b) s - C k
  let d := ionicMovedCentres C k z
  obtain ⟨W, hW, hDa, hDb, hWPath, w, hw, hwM, hwE⟩ :=
    rigidOccupation_oppositeNeutral_ray_of_margin m U ν σ q hσ hr C hUSep hUNear ⟨v', hv'⟩ hv'M
      hka.symm hkb.symm hab hOpp hNeutral hrs hrH hsH hScale hCk hFar hBudget'
  have hStationary (j : ι) (hj : j ≠ k) : d j = C j := by
    simp only [d, ionicMovedCentres, if_neg hj, add_zero]
  have hMoved : d k = oppositeNeutralReferenceRay (C a) (C b) s := by
    change C k + (if k = k then z else 0) = _
    rw [if_pos rfl]
    change C k + (oppositeNeutralReferenceRay (C a) (C b) s - C k) = _
    rw [add_comm, sub_add_cancel]
  have hPos (j : Fin m.nuclei) : W.val j = Y.val j + (d (ν j) - c (ν j)) := by
    have hPos₁ : U.val j = Y.val j + (C (ν j) - c (ν j)) := hU j
    have hPos₂ : W.val j = U.val j + (if ν j = k then z else 0) := hW j
    rw [hPos₂, hPos₁]
    change _ = Y.val j + ((C (ν j) + (if ν j = k then z else 0)) - c (ν j))
    abel
  have hDb' : dist (d k) (d b) = s + dist (c a) (c b) :=
    hDb.trans (congrArg (fun x : ℝ => s + x) (congrArg₂ dist hCa hCb))
  have hGeom := oppositeNeutral_inserted_layout_separation c hab hCore K target hH hs.le hPair
    hTargetCore hTargetPair (fun j hj => hTargetFar j hj s hs.le)
  have hShiftEq : oppositeNeutralReferenceRay (c a) (c b) s - C k = z := by
    dsimp only [z]
    rw [hCa, hCb]
  have hIsolation (i j : ι) (hij : i ≠ j) (h₁ : ¬ (i = a ∧ j = k)) (h₂ : ¬ (i = k ∧ j = a)) :
      min H (dist (c a) (c b)) ≤ dist (d i) (d j) := by
    have hDist := hGeom i j hij h₁ h₂
    change min H (dist (c a) (c b)) ≤
      dist (ionicMovedCentres C k (oppositeNeutralReferenceRay (c a) (c b) s - C k) i)
        (ionicMovedCentres C k (oppositeNeutralReferenceRay (c a) (c b) s - C k) j) at hDist
    rw [hShiftEq] at hDist
    exact hDist
  refine ⟨k, W, d, hka, hkb, hOpp, (hStationary a hka.symm).trans hCa,
    (hStationary b hkb.symm).trans hCb, hDa, hDb', ?_, hPos, hUPath.trans hWPath, hIsolation, w, hw, hwM, ?_⟩
  · intro j hjk hja hjb
    rw [hMoved, hStationary j hjk]
    exact hFar j hjk hja hjb s hs.le
  change closedFragmentEnergyForm m W m.electrons w ≤
    closedFragmentEnergyForm m U m.electrons v' + cost - 1 / (2 * s) at hwE
  change closedFragmentEnergyForm m W m.electrons w ≤ J + ((n : ℝ) + 1) * cost - 1 / (2 * s)
  rw [add_mul, one_mul, ← add_assoc]
  exact hwE.trans (sub_le_sub_right (add_le_add_right hv'E cost) _)

/-- Inserting an opposite charge produces the original labelled path and
its normalized occupation trial. -/
theorem rigidOccupation_insert_opposite_of_chargedNeutral_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (v : closedDirichletFormDomain (clusterOccupationSector r c q)) (hv : closedMass v.val = 1)
    {a b : ι} (hab : a ≠ b)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    (hNeutral : ((nuclearFragment m ν b).electrons : ℝ) - q.val b = 0)
    {s H : ℝ} (hrs : 4 * r < s) (hrH : 4 * r < H) (hsH : s ≤ 3 * H)
    (hScale : 16 * r * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ s)
    (hPair : dist (c a) (c b) ≤ H)
    (hOldCore : ∀ k : SpectatorOutsidePairIndex a b, 3 * H ≤ dist (c k.val) (c a))
    (hOldPair : Pairwise fun i j : SpectatorOutsidePairIndex a b => 2 * H ≤ dist (c i.val) (c j.val))
    {h : ℝ} :
    let cost := (4 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
    let n := 2 * Fintype.card (SpectatorOutsidePairIndex a b)
    closedFragmentEnergyForm m Y m.electrons v.val + ((n : ℝ) + 1) * cost < h →
    ∃ (k : ι) (W : Configuration m) (d : ι → Spatial),
      k ≠ a ∧ k ≠ b ∧
      (((nuclearFragment m ν k).electrons : ℝ) - q.val k) *
        (((nuclearFragment m ν a).electrons : ℝ) - q.val a) ≤ -1 ∧
      d a = c a ∧ d b = c b ∧ dist (d k) (d a) = s ∧ dist (d k) (d b) = s + dist (c a) (c b) ∧
      (∀ j, j ≠ k → j ≠ a → j ≠ b → H ≤ dist (d k) (d j)) ∧
      (∀ j, W.val j = Y.val j + (d (ν j) - c (ν j))) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector r d q),
        closedMass w = 1 ∧ closedFragmentEnergyForm m W m.electrons w ≤
          closedFragmentEnergyForm m Y m.electrons v.val + ((n : ℝ) + 1) * cost - 1 / (2 * s) := by
  intro cost n hEntry
  obtain ⟨k, W, d, hka, hkb, hOpp, hDa, hDb, hClose, hComp, hFar, hPlace, hPath, _, hw⟩ :=
    rigidOccupation_insert_opposite_of_chargedNeutral_margin_with_separation m Y ν σ q hσ hr c hc hY v hv
      hab hCharge hNeutral hrs hrH hsH hScale hPair hOldCore hOldPair hEntry
  exact ⟨k, W, d, hka, hkb, hOpp, hDa, hDb, hClose, hComp, hFar, hPlace, hPath, hw⟩

end Isomerization
