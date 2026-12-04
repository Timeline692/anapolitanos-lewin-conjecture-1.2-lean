import Isomerization.MultiClusterIonicFarField

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

open private abs_weighted_coulombPole_sub_monopole_le from Isomerization.MultiClusterIonicFarField in
set_option maxHeartbeats 4000000 in
/-- Absolute inverse-distance decay of the correlated representative field.
This applies to any total charge and retains the physical mass factor. -/
theorem abs_representativeIonicShiftField_le_inv_of_far
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, B ≤ ‖z‖ →
      |representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)) z| ≤
        (C / ‖z‖) * closedMass u.val := by
  classical
  let P := Fin m.nuclei ⊕ Fin n
  let I := assignedCoulombParticleIndices m ν σ a
  let w := moleculeCoulombParticleCharge m n
  let A := (∑ i ∈ I, |w i|) * ∑ j ∈ Iᶜ, |w j|
  let B := 2 * ((∑ k, ‖c k‖) + r)
  let N : ℝ := occupationAssignmentCellCount q
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
  let p (i : P) := moleculeCoulombPosition m Y i (n := n)
  let l (i : P) := i.elim ν σ
  let W (s : Spins n) (x : Positions n) := ‖v s x‖ ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨2 * B, 2 * A, by positivity, by positivity, fun z hz => ?_⟩
  have hzPos : 0 < ‖z‖ := (by positivity : 0 < 2 * B).trans_le hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzPos
  have hOff (s : Spins n) :
      ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s).mono
      fun x hx hx' => hx.trans (indicator_of_notMem hx' _)
  have hPoint (x : Positions n) (h : x ∈ clusterAssignmentCell r c σ)
      (i : P) : dist (p i x) (c (l i)) ≤ r := by
    cases i with
    | inl i => exact hY i
    | inr i => exact (h i).le
  have hNorm (x : Positions n) (hCell : x ∈ clusterAssignmentCell r c σ)
      (i : P) : ‖p i x‖ ≤ (∑ k, ‖c k‖) + r := by
    have h := dist_triangle (p i x) (c (l i)) 0
    rw [dist_zero_right, dist_zero_right] at h
    have hC := Finset.single_le_sum (f := fun k => ‖c k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (l i))
    linarith only [h, hC, hPoint x hCell i]
  have hPole (s : Spins n) (i j : P) :
      ∀ᵐ x : Positions n ∂volume, W s x ≠ 0 → ‖p j x - p i x‖ ≤ B := by
    filter_upwards [hOff s] with x hx hMass
    have hx' : x ∈ clusterAssignmentCell r c σ := by
      by_contra h
      exact hMass (by simp [W, hx h])
    exact (norm_sub_le _ _).trans (by dsimp only [B]; linarith only [hNorm x hx' i, hNorm x hx' j])
  have hMeas (i : P) : Measurable (p i) := by
    cases i with
    | inl i => exact measurable_const
    | inr i => exact measurable_pi_apply _
  let M (s : Spins n) := ∫ x, W s x
  let F (s : Spins n) (i j : P) := ∫ x, W s x * invDistance z (p j x - p i x)
  have hApprox (s : Spins n) (i j : P) :
      |F s i j - M s / ‖z‖| ≤ (2 * B / ‖z‖ ^ (2 : ℕ)) * M s :=
    abs_weighted_coulombPole_sub_monopole_le (W s) (spinorL2_integrable_norm_sq (v s))
      (fun _ => sq_nonneg _) (fun x => p j x - p i x) ((hMeas j).sub (hMeas i))
      z hz0 hz (hPole s i j)
  have hsmall : 2 * B / ‖z‖ ^ (2 : ℕ) ≤ 1 / ‖z‖ := by
    rw [div_le_div_iff₀ (pow_pos hzPos _) hzPos, pow_two, one_mul]
    exact mul_le_mul_of_nonneg_right hz hzPos.le
  have hTerms (s : Spins n) (i j : P) : |F s i j| ≤ (2 / ‖z‖) * M s := by
    have hM : 0 ≤ M s := integral_nonneg fun _ => sq_nonneg _
    have h := abs_add_le (F s i j - M s / ‖z‖) (M s / ‖z‖)
    rw [sub_add_cancel, abs_of_nonneg (div_nonneg hM hzPos.le)] at h
    have h' := mul_le_mul_of_nonneg_right hsmall hM
    linarith only [h, hApprox s i j, h', show M s / ‖z‖ = (1 / ‖z‖) * M s by ring,
      show (2 / ‖z‖) * M s = 2 * ((1 / ‖z‖) * M s) by ring]
  have hMass := closedOccupationAssignment_mass_factor hr hc q σ hσ u.property
  change N * ‖v‖ ^ 2 = _ at hMass
  rw [PiLp.norm_sq_eq_of_L2] at hMass
  simp_rw [spinorL2_norm_sq_eq_integral] at hMass
  change N * (∑ s, M s) = _ at hMass
  change |N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, w i * w j * F s i j)| ≤ _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, |w i * w j * F s i j|) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))) (Nat.cast_nonneg _)
    _ ≤ N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, |w i| * |w j| * ((2 / ‖z‖) * M s)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hTerms s i j) (by positivity)) (Nat.cast_nonneg _)
    _ = (2 * A / ‖z‖) * (N * ∑ s, M s) := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, A, div_eq_mul_inv]
      ring
    _ = _ := by rw [hMass]

/-- The full field tends uniformly to zero in the far exterior. -/
theorem abs_representativeIonicShiftField_eventually_lt
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (hu : closedMass u.val = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, 0 < S ∧ ∀ z : Spatial, S ≤ ‖z‖ →
      |representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)) z| < ε := by
  obtain ⟨B, C, hB, _, hFar⟩ := abs_representativeIonicShiftField_le_inv_of_far
    m Y ν σ a q hσ hr c hc hY u
  let S := max B (C / ε + 1)
  have hS : 0 < S := hB.trans_le (le_max_left _ _)
  refine ⟨S, hS, fun z hz => ?_⟩
  have hNorm : 0 < ‖z‖ := hS.trans_le hz
  have h := hFar z ((le_max_left _ _).trans hz)
  rw [hu, mul_one] at h
  refine h.trans_lt ((div_lt_iff₀ hNorm).mpr ?_)
  have h' := (le_max_right B (C / ε + 1)).trans hz
  have h'' : C / ε < ‖z‖ := by linarith only [h']
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp h''

end Isomerization
