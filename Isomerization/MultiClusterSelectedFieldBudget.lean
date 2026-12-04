import Isomerization.MultiClusterChargedContactSign

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private ionicMovedCentres_pairwise ionicMovedConfiguration from Isomerization.MultiClusterIonicPhysicalEscape in
open private measurable_assignedFragmentCoulombField from Isomerization.MultiClusterIonicRepresentativeContact in
set_option maxHeartbeats 5000000 in
/-- The actual one-fragment field has a uniform inverse-distance bound
throughout any region where the moved centre stays far from every
stationary centre. The estimate uses the original correlated state. -/
theorem abs_representativeIonicShiftField_le_of_stationaryCentre_separation
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    {H : ℝ} (hrH : 4 * r ≤ H) {z : Spatial}
    (hz : ∀ b ≠ a, H ≤ dist z (c b - c a)) :
    |representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)) z| ≤
      ((2 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)) * closedMass u.val := by
  let n := m.electrons
  let c' := ionicMovedCentres c a z
  have hSep (b : ι) (hb : b ≠ a) : 4 * r ≤ dist z (c b - c a) := hrH.trans (hz b hb)
  let W := ionicMovedConfiguration m Y ν hr c a z (ionicMovedCentres_pairwise c a hc hSep) hY
  have hN (j : Fin m.nuclei) : W.val j = Y.val j + if ν j = a then z else 0 := rfl
  let d : Positions n := fun i => if σ i = a then z else 0
  let V (x : Positions n) := assignedFragmentCoulombField m W ν σ (x + d) a
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
  let N : ℝ := occupationAssignmentCellCount q
  let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
  let M := 2 * (m.electrons : ℝ)
  let B := (2 / H) * M ^ (2 : ℕ)
  have hH : 0 < H := (by positivity : 0 < 4 * r).trans_le hrH
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hA (j : ι) : 0 ≤ A j := by dsimp only [A]; positivity
  have hSum : ∑ j, A j = M := by
    simp only [A, M, Finset.sum_add_distrib, ← Nat.cast_sum, sum_nuclearFragment_electrons m ν,
      q.property, two_mul]
  have hOne : A a ≤ M := by
    rw [← hSum]
    exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ _)
  have hRest : (∑ j ∈ Finset.univ.erase a, A j) ≤ M := by
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hA j
  have hSupp {x : Positions n} (hx : x ∈ clusterAssignmentCell r c σ) :
      ∀ i, dist (moleculeCoulombPosition m W i (x + d)) (c' (i.elim ν σ)) ≤ r := by
    intro i
    cases i with
    | inl i =>
      change dist (W.val i) (c (ν i) + if ν i = a then z else 0) ≤ r
      rw [hN]
      exact (dist_add_right _ _ _).trans_le (hY i)
    | inr i =>
      change dist (x i + d i) (c (σ i) + d i) ≤ r
      exact (dist_add_right _ _ _).trans_le (hx i).le
  have hPoint {x : Positions n} (hx : x ∈ clusterAssignmentCell r c σ) : |V x| ≤ B := by
    calc
      _ ≤ ∑ b ∈ Finset.univ.erase a, (2 / H) * A a * A b := by
        unfold V assignedFragmentCoulombField
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        have hba := (Finset.mem_erase.mp hb).1
        have hDist : H ≤ dist (c' a) (c' b) :=
          (hz b hba).trans_eq (dist_ionicMovedCentres_selected_eq c a b hba z).symm
        simpa only [A, hσ] using
          abs_assignedFragmentCrossCoulomb_le_of_far m W ν σ (x + d) c' a b hH hrH hDist (hSupp hx)
      _ ≤ B := by
        dsimp only [B]
        rw [← Finset.mul_sum, pow_two, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hOne hRest (Finset.sum_nonneg fun j _ => hA j) hM)
          (by positivity)
  have hMeas : Measurable V :=
    (measurable_assignedFragmentCoulombField m W ν σ a).comp (measurable_id.add measurable_const)
  have hOff (s : Spins n) : ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s).mono
      fun x hx hx' => hx.trans (indicator_of_notMem hx' _)
  have hDom (s : Spins n) : ∀ᵐ x : Positions n ∂volume,
      |V x * ‖v s x‖ ^ (2 : ℕ)| ≤ B * ‖v s x‖ ^ (2 : ℕ) := by
    filter_upwards [hOff s] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell r c σ
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v s x‖)]
      exact mul_le_mul_of_nonneg_right (hPoint hCell) (sq_nonneg _)
    · simp [hx hCell]
  have hIntegral (s : Spins n) :
      |∫ x, V x * ‖v s x‖ ^ (2 : ℕ)| ≤ B * ∫ x, ‖v s x‖ ^ (2 : ℕ) := by
    have hMajor := (spinorL2_integrable_norm_sq (v s)).const_mul B
    have hInt : Integrable (fun x => V x * ‖v s x‖ ^ (2 : ℕ)) :=
      hMajor.mono' (hMeas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (v s)).norm.pow 2))
        ((hDom s).mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)
    rw [← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono_ae hInt.abs hMajor (hDom s))
  have hMass := closedOccupationAssignment_mass_factor hr hc q σ hσ u.property
  change N * ‖v‖ ^ 2 = _ at hMass
  rw [PiLp.norm_sq_eq_of_L2] at hMass
  simp_rw [spinorL2_norm_sq_eq_integral] at hMass
  rw [representativeIonicShiftField_eq_physical_expectation m Y W ν σ a q hr c hY u z hSep hN]
  change |N * (∑ s : Spins n, ∫ x, V x * ‖v s x‖ ^ (2 : ℕ))| ≤ B * closedMass u.val
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← hMass]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun s _ => hIntegral s)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← Finset.mul_sum, mul_left_comm]

end Isomerization
