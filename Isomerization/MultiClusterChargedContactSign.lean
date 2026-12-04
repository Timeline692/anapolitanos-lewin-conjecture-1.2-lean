import Isomerization.MultiClusterChargedContact
import Isomerization.MultiClusterIonicRepresentativeContact

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
theorem dist_ionicMovedCentres_selected_eq (c : ι → Spatial) (a b : ι)
    (hb : b ≠ a) (z : Spatial) :
    dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = dist z (c b - c a) := by
  simp [ionicMovedCentres, hb, dist_eq_norm, show c a + z - c b = z - (c b - c a) by abel]

open private ionicMovedCentres_pairwise from Isomerization.MultiClusterIonicPhysicalEscape in
set_option maxHeartbeats 2800000 in
/-- The physical displaced state and the original representative give
the same contact-field expectation. The near monopole and the spectator
error therefore bound the actual shift field. -/
theorem representativeIonicShiftField_ge_contact_monopole
    (m : Molecule) (Y W : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) {a b : ι} (hab : a ≠ b)
    (q : ElectronAllocation ι n) (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    (z : Spatial) (hSep : ∀ k ≠ a, 4 * r ≤ dist z (c k - c a))
    (hN : ∀ j, W.val j = Y.val j + if ν j = a then z else 0)
    {L : ℝ} (hL : 0 < L) (hrL : 4 * r ≤ L)
    (hFar : ∀ k, k ≠ a → k ≠ b → L ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z k)) :
    let d := dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
    Q a * Q b / d - (4 * r / d ^ (2 : ℕ)) * A a * A b -
        ∑ k ∈ (Finset.univ.erase a).erase b, (2 / L) * A a * A k ≤
      representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)) z := by
  intro d Q A
  let c' := ionicMovedCentres c a z
  have hc' : Pairwise fun i j => 4 * r ≤ dist (c' i) (c' j) :=
    ionicMovedCentres_pairwise c a hc hSep
  have hW (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ r := by
    rw [hN j]
    exact (dist_add_right _ _ _).trans_le (hY j)
  let v := rigidOccupationClosedTransport hr hc hc' q σ hσ u
  have hvMass : closedMass v.val = 1 :=
    (rigidOccupationClosedTransport_mass_and_kinetic hr hc hc' q σ hσ u).1.trans hu
  have hLower := assignedFragmentCoulombField_representative_ge_monopole_sub_error
    m W ν hr c' hc' hW q σ hσ v hab hL hrL hFar
  change (Q a * Q b / d - (4 * r / d ^ (2 : ℕ)) * A a * A b -
      ∑ k ∈ (Finset.univ.erase a).erase b, (2 / L) * A a * A k) * closedMass v.val ≤ _ at hLower
  rw [hvMass, mul_one] at hLower
  have hWeight := rigidOccupationClosedTransport_weightedRepresentative hr hc hc' q σ hσ u
    (fun x => assignedFragmentCoulombField m W ν σ x a)
  have hD : assignmentCentreDisplacement σ c c' = fun i => if σ i = a then z else 0 :=
    funext fun i => add_sub_cancel_left _ _
  dsimp only at hWeight
  rw [hD] at hWeight
  have hPhysical := representativeIonicShiftField_eq_physical_expectation m Y W ν σ a q hr c hY u z hSep hN
  dsimp only at hPhysical
  rw [hWeight, ← hPhysical] at hLower
  exact hLower

/-- It suffices to control the contact errors using the square of twice
the total electron count. This bound is uniform over the assignment,
the contacted label, and all spectator counts. -/
theorem ionicContactBudget_of_total_charge_bound
    (m : Molecule) (ν : Fin m.nuclei → ι) (q : ElectronAllocation ι m.electrons)
    (a : ι) {r s L θ : ℝ} (hr : 0 ≤ r) (hL : 0 < L - s)
    (hBudget : θ + (4 * r / s ^ (2 : ℕ)) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) +
      (2 / (L - s)) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) < 1 / s) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
    ∀ b : ι, θ + (4 * r / s ^ (2 : ℕ)) * A a * A b +
      (∑ k ∈ (Finset.univ.erase a).erase b, (2 / (L - s)) * A a * A k) < 1 / s := by
  intro A b
  let M := 2 * (m.electrons : ℝ)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA (j : ι) : 0 ≤ A j := by dsimp only [A]; positivity
  have hSum : ∑ j, A j = M := by
    simp only [A, M, Finset.sum_add_distrib, ← Nat.cast_sum, sum_nuclearFragment_electrons m ν,
      q.property, two_mul]
  have hOne (j : ι) : A j ≤ M := by
    rw [← hSum]
    exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ _)
  have hRest : (∑ k ∈ (Finset.univ.erase a).erase b, A k) ≤ M := by
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hA j
  have hNear : (4 * r / s ^ (2 : ℕ)) * A a * A b ≤ (4 * r / s ^ (2 : ℕ)) * M ^ (2 : ℕ) := by
    rw [mul_assoc (4 * r / s ^ (2 : ℕ)), pow_two M]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hOne a) (hOne b) (hA b) hM) (by positivity)
  have hSpectator : (∑ k ∈ (Finset.univ.erase a).erase b, (2 / (L - s)) * A a * A k) ≤
      (2 / (L - s)) * M ^ (2 : ℕ) := by
    rw [← Finset.mul_sum, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hOne a) hRest (Finset.sum_nonneg fun _ _ => hA _) hM)
      (by positivity)
  exact (add_le_add (add_le_add_left hNear θ) hSpectator).trans_lt hBudget

set_option maxHeartbeats 4000000 in
/-- A charged contact with a sufficiently small strict field cutoff can
only meet an oppositely charged or neutral fragment. The endpoint
retains its physical strict path and the full spectator separation
inherited from the initial layout. -/
theorem chargedIonicPhysical_reaches_nonrepulsive_contactShell
    [Nontrivial ι] (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s θ L : ℝ} (hs : 4 * r < s) (hScale : s + 4 * r ≤ L)
    (hInitial : Pairwise fun i j => L ≤ dist (c i) (c j))
    (hCut :
      let F := representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
      F 0 < θ ∧ closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h)
    (hBudget :
      let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
      ∀ b ≠ a, θ + (4 * r / s ^ (2 : ℕ)) * A a * A b +
        (∑ k ∈ (Finset.univ.erase a).erase b, (2 / (L - s)) * A a * A k) < 1 / s) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
    let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
    ∃ (b : ι) (z : Spatial) (W : Configuration m), b ≠ a ∧
      JoinedIn (G ∩ {y | F y < θ}) 0 z ∧
      dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s ∧
      (∀ k, k ≠ a → k ≠ b →
        L - s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z k) ∧
        L ≤ dist (ionicMovedCentres c a z b) (ionicMovedCentres c a z k)) ∧
      (Q a * Q b < 0 ∨ Q b = 0) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r (ionicMovedCentres c a z) q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h := by
  intro Q F G
  have hrL : 4 * r ≤ L := by linarith only [hs, hScale, hr]
  have hsL : s ≤ L := by linarith only [hScale, hr]
  have hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j) := fun _ _ hij => hrL.trans (hInitial hij)
  obtain ⟨z, W, hz, hAll, ⟨b, hb, hbContact⟩, hW, hPath⟩ :=
    chargedIonicPhysical_reaches_contactShell m Y ν σ a q hσ hCharge hr c hc hY u hu hs
      (fun k hk => hsL.trans (hInitial hk.symm)) hCut
  let c' := ionicMovedCentres c a z
  have hStationary (k : ι) (hk : k ≠ a) : c' k = c k := by simp [c', ionicMovedCentres, hk]
  have hFar (k : ι) (hka : k ≠ a) (hkb : k ≠ b) :
      L - s ≤ dist (c' a) (c' k) ∧ L ≤ dist (c' b) (c' k) := by
    have hkFar : L ≤ dist (c' b) (c' k) := by
      rw [hStationary b hb, hStationary k hka]
      exact hInitial hkb.symm
    have hTri := dist_triangle (c' b) (c' a) (c' k)
    rw [dist_comm (c' b) (c' a), hbContact] at hTri
    exact ⟨by linarith only [hkFar, hTri], hkFar⟩
  have hSep (k : ι) (hk : k ≠ a) : 4 * r ≤ dist z (c k - c a) :=
    (hs.le.trans (hAll k hk)).trans_eq (dist_ionicMovedCentres_selected_eq c a k hk z)
  have hLsub : 0 < L - s := by linarith only [hr, hScale]
  have hrLsub : 4 * r ≤ L - s := by linarith only [hScale]
  have hLow := representativeIonicShiftField_ge_contact_monopole m Y W ν σ hb.symm q hσ hr c hc hY u hu z
    hSep hW hLsub hrLsub (fun k hka hkb => (hFar k hka hkb).1)
  let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
  change Q a * Q b / dist (c' a) (c' b) -
    (4 * r / dist (c' a) (c' b) ^ (2 : ℕ)) * A a * A b -
    ∑ k ∈ (Finset.univ.erase a).erase b, (2 / (L - s)) * A a * A k ≤ F z at hLow
  rw [hbContact] at hLow
  have hzθ : F z < θ := hz.target_mem.2
  have hSign : Q a * Q b ≤ 0 := by
    by_contra! hPos
    have hPos' : 0 < (((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a) *
        (((nuclearFragment m ν b).electrons : ℝ) - (clusterAssignmentAllocation σ).val b) := by
      simpa only [hσ, Q] using hPos
    have hOne : 1 ≤ Q a * Q b := by
      simpa only [hσ, Q] using one_le_assignedFragment_chargeProduct_of_pos m ν σ a b hPos'
    have hsPos : 0 < s := (by positivity : 0 < 4 * r).trans hs
    have hRepel := div_le_div_of_nonneg_right hOne hsPos.le
    have hB := hBudget b hb
    linarith only [hRepel, hLow, hzθ, hB]
  have hCases : Q a * Q b < 0 ∨ Q b = 0 := by
    refine hSign.lt_or_eq.imp_right ?_
    exact fun h => (mul_eq_zero.mp h).resolve_left hCharge
  obtain ⟨v, hv, hvMass, hvEnergy⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
    m Y W ν σ a q hσ hr c hc hY u z hSep hW
  have hE : closedFragmentEnergyForm m W m.electrons v < h := by
    have hC : closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h := hCut.2
    change closedFragmentEnergyForm m W m.electrons v =
      closedFragmentEnergyForm m Y m.electrons u.val + (F z - F 0) at hvEnergy
    linarith only [hvEnergy, hC, hzθ]
  exact ⟨b, z, W, hb, hz, hbContact, hFar, hCases, hW, hPath, v, hv, hvMass.trans hu, hE⟩

end Isomerization
