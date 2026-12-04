import Isomerization.MultiClusterSelectedFieldBudget

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private ionicMovedCentres_pairwise ionicMovedConfiguration integrable_ionicMovedField_weight
  from Isomerization.MultiClusterIonicPhysicalEscape in
set_option maxHeartbeats 6000000 in
/-- A moving opposite charge has a negative inverse-distance contribution
near a charged-neutral core. Every other fragment contributes only the
stated inverse-distance error, even for a correlated occupation trial. -/
theorem representativeIonicShiftField_le_oppositeNeutral_core
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (v : closedDirichletFormDomain (clusterOccupationSector r c q)) (hv : closedMass v.val = 1)
    {k a b : ι} (hak : a ≠ k) (hbk : b ≠ k) (hab : a ≠ b)
    (hOpp : (((nuclearFragment m ν k).electrons : ℝ) - q.val k) *
      (((nuclearFragment m ν a).electrons : ℝ) - q.val a) ≤ -1)
    (hNeutral : ((nuclearFragment m ν b).electrons : ℝ) - q.val b = 0)
    {u H : ℝ} (hru : 4 * r ≤ u) (hrH : 4 * r ≤ H)
    (hScale : 16 * r * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ u)
    {z : Spatial} (hz : dist z (c a - c k) = u)
    (hCompanion : u ≤ dist z (c b - c k))
    (hFar : ∀ j, j ≠ k → j ≠ a → j ≠ b → H ≤ dist z (c j - c k)) :
    representativeIonicShiftField m Y ν σ k q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons v.val)) z ≤
      -(1 / (2 * u)) + (2 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) := by
  let n := m.electrons
  let c' := ionicMovedCentres c k z
  have hu : 0 < u := (by positivity : 0 < 4 * r).trans_le hru
  have hH : 0 < H := (by positivity : 0 < 4 * r).trans_le hrH
  have hSep (j : ι) (hj : j ≠ k) : 4 * r ≤ dist z (c j - c k) := by
    by_cases ha : j = a
    · subst j
      exact hru.trans_eq hz.symm
    by_cases hb : j = b
    · subst j
      exact hru.trans hCompanion
    exact hrH.trans (hFar j hj ha hb)
  have hc' := ionicMovedCentres_pairwise c k hc hSep
  let W := ionicMovedConfiguration m Y ν hr c k z hc' hY
  have hN (j : Fin m.nuclei) : W.val j = Y.val j + if ν j = k then z else 0 := rfl
  have hW (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ r := by
    rw [hN]
    exact (dist_add_right _ _ _).trans_le (hY j)
  let d : Positions n := fun i => if σ i = k then z else 0
  let V (x : Positions n) := assignedFragmentCoulombField m W ν σ (x + d) k
  let w := occupationAssignmentPhysicalComponent r c σ (formEmbedding n v.val)
  let N : ℝ := occupationAssignmentCellCount q
  let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
  let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
  let M := 2 * (m.electrons : ℝ)
  let B := -(1 / (2 * u)) + (2 / H) * M ^ (2 : ℕ)
  let S := (Finset.univ.erase k).erase a
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA (j : ι) : 0 ≤ A j := by dsimp only [A]; positivity
  have hSum : ∑ j, A j = M := by
    simp only [A, M, Finset.sum_add_distrib, ← Nat.cast_sum, sum_nuclearFragment_electrons m ν,
      q.property, two_mul]
  have hOne (j : ι) : A j ≤ M := by
    rw [← hSum]
    exact Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ _)
  have hRest : (∑ j ∈ S.erase b, A j) ≤ M := by
    rw [← hSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hA j
  have hErr (R : ℝ) (hR : u ≤ R) (j : ι) :
      (4 * r / R ^ (2 : ℕ)) * A k * A j ≤ (4 * r / u ^ (2 : ℕ)) * M ^ (2 : ℕ) := by
    have hQuant := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * r) (pow_pos hu 2)
      (pow_le_pow_left₀ hu.le hR 2)
    rw [mul_assoc, pow_two M]
    exact mul_le_mul hQuant (mul_le_mul (hOne k) (hOne j) (hA j) hM) (by positivity) (by positivity)
  have hTwo : 2 * ((4 * r / u ^ (2 : ℕ)) * M ^ (2 : ℕ)) ≤ 1 / (2 * u) := by
    calc
      _ = (8 * r * M ^ (2 : ℕ)) / u ^ (2 : ℕ) := by ring
      _ ≤ (u / 2) / u ^ (2 : ℕ) := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg u)
        have h : 16 * r * M ^ (2 : ℕ) ≤ u := hScale
        linarith only [h]
      _ = _ := by field_simp
  have hSupp {x : Positions n} (hx : x ∈ clusterAssignmentCell r c σ) :
      ∀ i, dist (moleculeCoulombPosition m W i (x + d)) (c' (i.elim ν σ)) ≤ r := by
    intro i
    cases i with
    | inl i => exact hW i
    | inr i =>
      change dist (x i + d i) (c (σ i) + d i) ≤ r
      exact (dist_add_right _ _ _).trans_le (hx i).le
  have hPoint {x : Positions n} (hx : x ∈ clusterAssignmentCell r c σ) : V x ≤ B := by
    let I (j : ι) := assignedFragmentCrossCoulomb m W ν σ (x + d) k j
    have hMono (j : ι) (hj : j ≠ k) :
        I j ≤ Q k * Q j / dist (c' k) (c' j) +
          (4 * r / dist (c' k) (c' j) ^ (2 : ℕ)) * A k * A j := by
      have hD : 0 < dist (c' k) (c' j) := (by positivity : 0 < 4 * r).trans_le (hc' hj.symm)
      have hErr' := abs_assignedFragmentCrossCoulomb_sub_monopole_le
        m W ν σ (x + d) c' k j hD (hc' hj.symm) (hSupp hx)
      have hRaw : |I j - Q k * Q j / dist (c' k) (c' j)| ≤
          (4 * r / dist (c' k) (c' j) ^ (2 : ℕ)) * A k * A j := by
        simpa only [I, Q, A, hσ] using hErr'
      linarith only [(abs_le.mp hRaw).2]
    have hdA : dist (c' k) (c' a) = u := (dist_ionicMovedCentres_selected_eq c k a hak z).trans hz
    have hIa := hMono a hak
    rw [hdA] at hIa
    have haBound : I a ≤ -1 / u + (4 * r / u ^ (2 : ℕ)) * M ^ (2 : ℕ) :=
      hIa.trans (add_le_add (div_le_div_of_nonneg_right hOpp hu.le) (hErr u le_rfl a))
    have hdB : u ≤ dist (c' k) (c' b) :=
      hCompanion.trans_eq (dist_ionicMovedCentres_selected_eq c k b hbk z).symm
    have hIb := hMono b hbk
    rw [show Q b = 0 from hNeutral, mul_zero, zero_div, zero_add] at hIb
    have hbBound := hIb.trans (hErr _ hdB b)
    have hRem : (∑ j ∈ S.erase b, I j) ≤ (2 / H) * M ^ (2 : ℕ) := by
      calc
        _ ≤ ∑ j ∈ S.erase b, (2 / H) * A k * A j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hh : j ≠ b ∧ j ≠ a ∧ j ≠ k := by
            simpa only [S, Finset.mem_erase, Finset.mem_univ, and_true] using hj
          obtain ⟨hjb, hja, hjk⟩ := hh
          have hD : H ≤ dist (c' k) (c' j) := (hFar j hjk hja hjb).trans_eq
            (dist_ionicMovedCentres_selected_eq c k j hjk z).symm
          have hEach := abs_assignedFragmentCrossCoulomb_le_of_far
            m W ν σ (x + d) c' k j hH hrH hD (hSupp hx)
          exact (le_abs_self _).trans (by simpa only [I, A, hσ] using hEach)
        _ ≤ _ := by
          rw [← Finset.mul_sum, pow_two M, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hOne k) hRest (Finset.sum_nonneg fun j _ => hA j) hM) (by positivity)
    have hSplitA : I a + (∑ j ∈ S, I j) = V x := by
      simpa only [S, V, I, assignedFragmentCoulombField] using
        Finset.add_sum_erase (Finset.univ.erase k) I (by simp [hak] : a ∈ Finset.univ.erase k)
    have hSplitB : I b + (∑ j ∈ S.erase b, I j) = ∑ j ∈ S, I j :=
      Finset.add_sum_erase S I (by simp [S, hbk, hab.symm])
    have hInv : (-1 : ℝ) / u = -2 * (1 / (2 * u)) := by ring
    rw [hInv] at haBound
    dsimp only [B]
    linarith only [hSplitA, hSplitB, haBound, hbBound, hRem, hTwo]
  have hIntegral (s : Spins n) : (∫ x, V x * ‖w s x‖ ^ (2 : ℕ)) ≤ B * ∫ x, ‖w s x‖ ^ (2 : ℕ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_ionicMovedField_weight m W ν σ hr c k z hc' hW q v s)
      ((spinorL2_integrable_norm_sq (w s)).const_mul B) ?_
    filter_upwards [occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n v.val) s] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell r c σ
    · exact mul_le_mul_of_nonneg_right (hPoint hCell) (sq_nonneg _)
    · have hZero : w s x = 0 := hx.trans (indicator_of_notMem hCell _)
      simp [hZero]
  have hMass := closedOccupationAssignment_mass_factor hr hc q σ hσ v.property
  change N * ‖w‖ ^ 2 = _ at hMass
  rw [PiLp.norm_sq_eq_of_L2] at hMass
  simp_rw [spinorL2_norm_sq_eq_integral] at hMass
  rw [representativeIonicShiftField_eq_physical_expectation m Y W ν σ k q hr c hY v z hSep hN]
  change N * (∑ s : Spins n, ∫ x, V x * ‖w s x‖ ^ (2 : ℕ)) ≤ B
  calc
    _ ≤ N * (∑ s : Spins n, B * ∫ x, ‖w s x‖ ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hIntegral s) (Nat.cast_nonneg _)
    _ = B := by rw [← Finset.mul_sum, mul_left_comm, hMass, hv, mul_one]

end Isomerization
