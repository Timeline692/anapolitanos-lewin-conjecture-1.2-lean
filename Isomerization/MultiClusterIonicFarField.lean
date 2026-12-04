import Isomerization.MultiClusterIonicFieldMean

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

private theorem abs_weighted_coulombPole_sub_monopole_le
    {P : Type*} [MeasurableSpace P] {μ : Measure P} (w : P → ℝ) (hw : Integrable w μ)
    (hwNonneg : ∀ p, 0 ≤ w p) (p : P → Spatial) (hp : Measurable p)
    (z : Spatial) {B : ℝ} (hz : z ≠ 0) (hFar : 2 * B ≤ ‖z‖)
    (hSupp : ∀ᵐ x ∂μ, w x ≠ 0 → ‖p x‖ ≤ B) :
    |(∫ x, w x * invDistance z (p x) ∂μ) - (∫ x, w x ∂μ) / ‖z‖| ≤
      (2 * B / ‖z‖ ^ (2 : ℕ)) * ∫ x, w x ∂μ := by
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hInv (x : P) (hx : ‖p x‖ ≤ B) :
      |invDistance z (p x) - r⁻¹| ≤ 2 * B / r ^ (2 : ℕ) := by
    have hGeom : dist z z + dist (p x) 0 ≤ dist z (0 : Spatial) / 2 := by
      rw [dist_self, zero_add, dist_zero_right, dist_zero_right]
      linarith only [hFar, hx]
    have h := abs_inv_dist_sub_inv_centre_dist_le_of_offsets z (p x) z 0
      (by rwa [dist_zero_right]) hGeom
    simp only [dist_self, zero_add, dist_zero_right] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (sq_nonneg r))
  have hDiff : Integrable (fun x => w x * (invDistance z (p x) - r⁻¹)) μ := by
    refine (hw.const_mul (2 * B / r ^ (2 : ℕ))).mono'
      (hw.aestronglyMeasurable.mul (((measurable_const.dist hp).inv.sub measurable_const).aestronglyMeasurable)) ?_
    filter_upwards [hSupp] with x hx
    by_cases hw0 : w x = 0
    · simp [hw0]
    rw [norm_mul, Real.norm_of_nonneg (hwNonneg x), Real.norm_eq_abs, mul_comm (w x)]
    exact mul_le_mul_of_nonneg_right (hInv x (hx hw0)) (hwNonneg x)
  have hMain : Integrable (fun x => w x * invDistance z (p x)) μ := by
    refine (hDiff.add (hw.mul_const r⁻¹)).congr (.of_forall fun x => ?_)
    change (w x * (invDistance z (p x) - r⁻¹) + w x * r⁻¹) = _
    ring
  rw [div_eq_mul_inv, ← integral_mul_const, ← integral_sub hMain (hw.mul_const r⁻¹), ← integral_const_mul]
  simp only [← mul_sub]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hDiff.abs (hw.const_mul _) ?_)
  filter_upwards [hSupp] with x hx
  by_cases hw0 : w x = 0
  · simp [hw0]
  rw [abs_mul, abs_of_nonneg (hwNonneg x), mul_comm (w x)]
  exact mul_le_mul_of_nonneg_right (hInv x (hx hw0)) (hwNonneg x)

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 4500000 in
/-- Outside a ball enclosing every possible pole, the entire correlated
field has the negative monopole of the moved charge. The error is
uniform over directions and is quadratic in the inverse displacement. -/
theorem abs_representativeIonicShiftField_sub_far_monopole_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (hu : closedMass u.val = 1) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, 2 * B ≤ ‖z‖ →
      |representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)) z -
        (-((((nuclearFragment m ν a).electrons : ℝ) - q.val a) ^ (2 : ℕ)) / ‖z‖)| ≤
          C / ‖z‖ ^ (2 : ℕ) := by
  classical
  let P := Fin m.nuclei ⊕ Fin m.electrons
  let I := assignedCoulombParticleIndices m ν σ a
  let w := moleculeCoulombParticleCharge m m.electrons
  let Q := ((nuclearFragment m ν a).electrons : ℝ) - q.val a
  let A := (∑ i ∈ I, |w i|) * ∑ j ∈ Iᶜ, |w j|
  let B := 2 * ((∑ k, ‖c k‖) + r)
  let N : ℝ := occupationAssignmentCellCount q
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)
  let p (i : P) := moleculeCoulombPosition m Y i (n := m.electrons)
  let l (i : P) := i.elim ν σ
  let W (s : Spins m.electrons) (x : Positions m.electrons) := ‖v s x‖ ^ 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨B, 2 * B * A, hB, by positivity, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith only [hB, hz]
  have hOff (s : Spins m.electrons) :
      ∀ᵐ x : Positions m.electrons ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding m.electrons u.val) s).mono
      fun x hx hx' => hx.trans (indicator_of_notMem hx' _)
  have hPoint (x : Positions m.electrons) (h : x ∈ clusterAssignmentCell r c σ)
      (i : P) : dist (p i x) (c (l i)) ≤ r := by
    cases i with
    | inl i => exact hY i
    | inr i => exact (h i).le
  have hNorm (x : Positions m.electrons) (hCell : x ∈ clusterAssignmentCell r c σ)
      (i : P) : ‖p i x‖ ≤ (∑ k, ‖c k‖) + r := by
    have h := dist_triangle (p i x) (c (l i)) 0
    rw [dist_zero_right, dist_zero_right] at h
    have hC := Finset.single_le_sum (f := fun k => ‖c k‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (l i))
    linarith only [h, hC, hPoint x hCell i]
  have hPole (s : Spins m.electrons) (i j : P) :
      ∀ᵐ x : Positions m.electrons ∂volume, W s x ≠ 0 → ‖p j x - p i x‖ ≤ B := by
    filter_upwards [hOff s] with x hx hMass
    have hx' : x ∈ clusterAssignmentCell r c σ := by
      by_contra h
      exact hMass (by simp [W, hx h])
    exact (norm_sub_le _ _).trans (by dsimp only [B]; linarith only [hNorm x hx' i, hNorm x hx' j])
  have hMeas (i : P) : Measurable (p i) := by
    cases i
    · exact measurable_const
    · exact measurable_pi_apply _
  let D := 2 * B / ‖z‖ ^ (2 : ℕ)
  let M (s : Spins m.electrons) := ∫ x, W s x
  let F (s : Spins m.electrons) (i j : P) := ∫ x, W s x * invDistance z (p j x - p i x)
  have hApprox (s : Spins m.electrons) (i j : P) :
      |F s i j - M s / ‖z‖| ≤ D * M s :=
    abs_weighted_coulombPole_sub_monopole_le (W s) (spinorL2_integrable_norm_sq (v s))
      (fun _ => sq_nonneg _) (fun x => p j x - p i x) ((hMeas j).sub (hMeas i))
      z hz0 hz (hPole s i j)
  have hErr (s : Spins m.electrons) (i j : P) :
      |w i * w j * (F s i j - M s / ‖z‖)| ≤ |w i| * |w j| * D * M s := by
    rw [abs_mul, abs_mul, mul_assoc (|w i| * |w j|)]
    exact mul_le_mul_of_nonneg_left (hApprox s i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hQa : (∑ i ∈ I, w i) = Q := by
    rw [show (∑ i ∈ I, w i) = _ from sum_assignedCoulombParticleCharge m ν σ a, hσ]
  have hNeutral : (∑ i : P, w i) = 0 := by
    simp only [P, Fintype.sum_sum_type, w, moleculeCoulombParticleCharge, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one, Molecule.electrons, Nat.cast_sum,
      add_neg_cancel]
  have hRest : (∑ j ∈ Iᶜ, w j) = -Q := by
    have h := Finset.sum_add_sum_compl I w
    rw [hQa, hNeutral] at h
    linarith only [h]
  have hMass := closedOccupationAssignment_mass_factor hr hc q σ hσ u.property
  change N * ‖v‖ ^ 2 = closedMass u.val at hMass
  rw [PiLp.norm_sq_eq_of_L2] at hMass
  simp_rw [spinorL2_norm_sq_eq_integral] at hMass
  rw [hu] at hMass
  change N * (∑ s, M s) = 1 at hMass
  have hMono : N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, w i * w j * (M s / ‖z‖)) =
      -Q ^ (2 : ℕ) / ‖z‖ := by
    calc
      _ = N * (∑ s, M s) * (-Q ^ (2 : ℕ) / ‖z‖) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hQa, hRest, div_eq_mul_inv]
        ring
      _ = _ := by rw [hMass, one_mul]
  change |N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, w i * w j * F s i j) - (-Q ^ (2 : ℕ) / ‖z‖)| ≤ _
  rw [← hMono, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, |w i * w j * (F s i j - M s / ‖z‖)|) :=
      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))) (Nat.cast_nonneg _)
    _ ≤ N * (∑ s, ∑ i ∈ I, ∑ j ∈ Iᶜ, |w i| * |w j| * D * M s) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hErr s i j) (Nat.cast_nonneg _)
    _ = N * (∑ s, M s) * (D * A) := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, A]
      ring
    _ = _ := by rw [hMass]; dsimp only [D]; ring

/-- The signed monopole gives an upper bound with a uniform inverse-square
error for a normalized, possibly correlated trial. -/
theorem representativeIonicShiftField_le_far_monopole
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (hu : closedMass u.val = 1) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, 2 * B ≤ ‖z‖ →
      representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)) z ≤
        -((((nuclearFragment m ν a).electrons : ℝ) - q.val a) ^ (2 : ℕ)) / ‖z‖ +
          C / ‖z‖ ^ (2 : ℕ) := by
  obtain ⟨B, C, hB, hC, h⟩ := abs_representativeIonicShiftField_sub_far_monopole_le
    m Y ν σ a q hσ hr c hc hY u hu
  exact ⟨B, C, hB, hC, fun z hz => sub_le_iff_le_add'.mp ((le_abs_self _).trans (h z hz))⟩

/-- A neutral moved fragment has inverse-square far decay in any normalized
correlated representative of an overall neutral allocation. -/
theorem abs_representativeIonicShiftField_le_inv_sq_of_neutral
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a = 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (hu : closedMass u.val = 1) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, B ≤ ‖z‖ →
      |representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)) z| ≤
          C / ‖z‖ ^ (2 : ℕ) := by
  obtain ⟨B, C, hB, hC, h⟩ := abs_representativeIonicShiftField_sub_far_monopole_le
    m Y ν σ a q hσ hr c hc hY u hu
  refine ⟨2 * B, C, by positivity, hC, fun z hz => ?_⟩
  simpa only [hCharge, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, sub_zero] using h z hz

/-- Every sufficiently far displacement gives a strictly negative field
for a charged fragment in an overall neutral allocation. -/
theorem representativeIonicShiftField_eventually_far_negative
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (hu : closedMass u.val = 1) :
    ∃ S : ℝ, 0 < S ∧ ∀ z : Spatial, S ≤ ‖z‖ →
      representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val)) z <
      0 := by
  obtain ⟨B, C, hB, hC, hUpper⟩ := representativeIonicShiftField_le_far_monopole
    m Y ν σ a q hσ hr c hc hY u hu
  let A := (((nuclearFragment m ν a).electrons : ℝ) - q.val a) ^ (2 : ℕ)
  have hA : 0 < A := sq_pos_of_ne_zero hCharge
  let S := max (2 * B) (C / A + 1)
  have hS : 0 < S := (by positivity : 0 < 2 * B).trans_le (le_max_left _ _)
  refine ⟨S, hS, fun z hz => ?_⟩
  have hNorm : 0 < ‖z‖ := hS.trans_le hz
  have hGap : C < A * ‖z‖ := by
    have h := ((le_max_right (2 * B) (C / A + 1)).trans hz)
    have h' := (div_lt_iff₀ hA).mp (show C / A < ‖z‖ by linarith only [h])
    rwa [mul_comm] at h'
  have h := hUpper z ((le_max_left _ _).trans hz)
  change _ ≤ -A / ‖z‖ + C / ‖z‖ ^ (2 : ℕ) at h
  refine h.trans_lt ?_
  have hSmall : C / ‖z‖ ^ (2 : ℕ) < A / ‖z‖ := by
    rw [div_lt_div_iff₀ (pow_pos hNorm _) hNorm, pow_two, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hGap hNorm
  rw [neg_div]
  linarith only [hSmall]

end Isomerization
