import Isomerization.MultiClusterIonicContact
import Isomerization.FermionBoundedMultiplier
import Isomerization.OccupationRepresentativeL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Keep the assignments of the two interacting fragments within their
balls. The remaining electronic coordinates are unrestricted. -/
def assignedFragmentPairRegion (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) :
    Set (Positions n) :=
  {x | ∀ i, σ i = a ∨ σ i = b → dist (x i) (c (σ i)) ≤ R}

omit [Fintype ι] [DecidableEq ι] in
theorem measurableSet_assignedFragmentPairRegion
    (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) :
    MeasurableSet (assignedFragmentPairRegion R c σ a b) := by
  classical
  change MeasurableSet {x : Positions n | ∀ i, σ i = a ∨ σ i = b → dist (x i) (c (σ i)) ≤ R}
  rw [show {x : Positions n | ∀ i, σ i = a ∨ σ i = b → dist (x i) (c (σ i)) ≤ R} =
    ⋂ i, {x : Positions n | σ i = a ∨ σ i = b → dist (x i) (c (σ i)) ≤ R} by ext x; simp]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : σ i = a ∨ σ i = b
  · simp only [hi, true_implies]
    exact measurableSet_le ((measurable_pi_apply i).dist measurable_const) measurable_const
  · simp only [hi, false_implies, setOf_true, MeasurableSet.univ]

omit [Fintype ι] [DecidableEq ι] in
theorem assignedFragmentCrossCoulomb_eq_of_eq_on_pair (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (a b : ι) {x y : Positions n}
    (hxy : ∀ i, σ i = a ∨ σ i = b → x i = y i) :
    assignedFragmentCrossCoulomb m Y ν σ x a b = assignedFragmentCrossCoulomb m Y ν σ y a b := by
  classical
  have hPos (i : Fin m.nuclei ⊕ Fin n) (hi : i.elim ν σ = a ∨ i.elim ν σ = b) :
      moleculeCoulombPosition m Y i x = moleculeCoulombPosition m Y i y := by
    cases i with
    | inl j => rfl
    | inr j => exact hxy j hi
  unfold assignedFragmentCrossCoulomb
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hPos i (Or.inl ((mem_assignedCoulombParticleIndices m ν σ a i).mp hi)),
    hPos j (Or.inr ((mem_assignedCoulombParticleIndices m ν σ b j).mp hj))]

/-- The literal signed pair interaction, set to zero outside the two
selected electronic balls. This cutoff does not involve spectators. -/
def assignedFragmentPairClippedCross (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) : Positions n → ℝ :=
  (assignedFragmentPairRegion R c σ a b).indicator (fun x => assignedFragmentCrossCoulomb m Y ν σ x a b)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_assignedFragmentPairClippedCross (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) :
    Measurable (assignedFragmentPairClippedCross m Y ν R c σ a b) := by
  classical
  have hp (i : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y i) := by
    cases i
    · exact measurable_const
    · exact measurable_pi_apply _
  apply Measurable.indicator _ (measurableSet_assignedFragmentPairRegion R c σ a b)
  unfold assignedFragmentCrossCoulomb
  exact Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul ((hp i).dist (hp j)).inv

omit [Fintype ι] [DecidableEq ι] in
theorem assignedFragmentPairClippedCross_eq_of_eq_on_pair (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) {x y : Positions n}
    (hxy : ∀ i, σ i = a ∨ σ i = b → x i = y i) :
    assignedFragmentPairClippedCross m Y ν R c σ a b x =
      assignedFragmentPairClippedCross m Y ν R c σ a b y := by
  classical
  have hMem : x ∈ assignedFragmentPairRegion R c σ a b ↔ y ∈ assignedFragmentPairRegion R c σ a b := by
    constructor
    · intro hx i hi
      rw [← hxy i hi]
      exact hx i hi
    · intro hy i hi
      rw [hxy i hi]
      exact hy i hi
  by_cases hx : x ∈ assignedFragmentPairRegion R c σ a b
  · simp only [assignedFragmentPairClippedCross, indicator_of_mem hx, indicator_of_mem (hMem.mp hx)]
    exact assignedFragmentCrossCoulomb_eq_of_eq_on_pair m Y ν σ a b hxy
  · simp only [assignedFragmentPairClippedCross, indicator_of_notMem hx, indicator_of_notMem (mt hMem.mpr hx)]

/-- The bound on the clipped pair involves only that centre separation. -/
theorem abs_assignedFragmentPairClippedCross_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    {R F : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (x : Positions n) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    |assignedFragmentPairClippedCross m Y ν R c σ a b x| ≤ (2 / F) * A a * A b := by
  intro A
  by_cases hx : x ∈ assignedFragmentPairRegion R c σ a b
  · let y (i : Fin n) := if σ i = a ∨ σ i = b then x i else c (σ i)
    have hxy (i : Fin n) (hi : σ i = a ∨ σ i = b) : x i = y i := by simp only [y, if_pos hi]
    have hSupp (i : Fin m.nuclei ⊕ Fin n) :
        dist (moleculeCoulombPosition m Y i y) (c (i.elim ν σ)) ≤ R := by
      cases i with
      | inl j => exact hY j
      | inr j =>
        change dist (y j) (c (σ j)) ≤ R
        by_cases hj : σ j = a ∨ σ j = b
        · rw [← hxy j hj]
          exact hx j hj
        · simpa only [y, if_neg hj, dist_self] using hR
    rw [assignedFragmentPairClippedCross, indicator_of_mem hx,
      assignedFragmentCrossCoulomb_eq_of_eq_on_pair m Y ν σ a b hxy]
    exact abs_assignedFragmentCrossCoulomb_le_of_far m Y ν σ y c a b hF hRF hFar hSupp
  · rw [assignedFragmentPairClippedCross, indicator_of_notMem hx, abs_zero]
    dsimp only [A]
    positivity

omit [Fintype ι] [DecidableEq ι] in
theorem assignedFragmentPairClippedCross_eq_on_cell (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    {R r : ℝ} (hr : r ≤ R) {x : Positions n} (hx : x ∈ clusterAssignmentCell r c σ) :
    assignedFragmentPairClippedCross m Y ν R c σ a b x = assignedFragmentCrossCoulomb m Y ν σ x a b :=
  indicator_of_mem (show x ∈ assignedFragmentPairRegion R c σ a b from fun i _ => (hx i).le.trans hr) _

private theorem abs_ambientMultiplier_diag_sub_le (f : Positions n → ℝ)
    (hf : AEStronglyMeasurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (u v : FermionAmbientL2 n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |(inner ℂ v (ambientBoundedMultiplier f hf hB v)).re -
        (inner ℂ u (ambientBoundedMultiplier f hf hB u)).re| ≤ 2 * B * ‖v - u‖ := by
  let W := ambientBoundedMultiplier f hf hB
  have hB₀ : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  have hW (x : FermionAmbientL2 n) : ‖W x‖ ≤ B * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB₀ (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (measurableScalarMultiplierL2_norm_le f hf hB (x s)) 2
  have hEq : inner ℂ v (W v) - inner ℂ u (W u) =
      inner ℂ (v - u) (W v) + inner ℂ u (W (v - u)) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  calc
    _ = |(inner ℂ v (W v) - inner ℂ u (W u)).re| := by rw [Complex.sub_re]
    _ ≤ ‖inner ℂ v (W v) - inner ℂ u (W u)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v - u‖ * ‖W v‖ + ‖u‖ * ‖W (v - u)‖ := by
      rw [hEq]
      exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖v - u‖ * (B * ‖v‖) + ‖u‖ * (B * ‖v - u‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (hW v) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hW (v - u)) (norm_nonneg _))
    _ = _ := by rw [hu, hv]; ring

private theorem ambientMultiplier_diag_eq_realIntegral (f : Positions n → ℝ)
    (hf : AEStronglyMeasurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : FermionAmbientL2 n) :
    (inner ℂ u (ambientBoundedMultiplier f hf hB u)).re = ∑ s : Spins n, ∫ x, f x * ‖u s x‖ ^ 2 := by
  simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hIntegral : (∫ x, inner ℂ (u s x) (ambientBoundedMultiplier f hf hB u s x)) =
      ∫ x, (↑(f x * ‖u s x‖ ^ 2) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ambientBoundedMultiplier_ae f hf hB u s] with x hx
    rw [hx, Complex.real_smul, RCLike.inner_apply', Complex.ofReal_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    ring
  rw [hIntegral, integral_complex_ofReal, Complex.ofReal_re]

set_option maxHeartbeats 6500000 in
/-- The literal pair expectation in a normalized assignment-supported
state changes by at most twice the clipped pair operator bound times the
distance to another normalized state. The replacement state can extend
outside the balls and can be compared in any chosen unit phase. -/
theorem abs_assignedPairCrossExpectation_sub_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    {R r F : ℝ} (hR : 0 ≤ R) (hr : r ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u v : FermionAmbientL2 n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hSupp : ∀ s : Spins n, ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → u s x = 0)
    (phase : ℂ) (hPhaseNorm : ‖phase‖ = 1) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let B := (2 / F) * A a * A b
    |(∑ s : Spins n, ∫ x, assignedFragmentPairClippedCross m Y ν R c σ a b x * ‖v s x‖ ^ 2) -
      (∑ s : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖u s x‖ ^ 2)| ≤
      2 * B * ‖phase • v - u‖ := by
  intro A B
  let f := assignedFragmentPairClippedCross m Y ν R c σ a b
  have hf : AEStronglyMeasurable f (volume : Measure (Positions n)) :=
    (measurable_assignedFragmentPairClippedCross m Y ν R c σ a b).aestronglyMeasurable
  have hB (x : Positions n) : ‖f x‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using abs_assignedFragmentPairClippedCross_le m Y ν c σ a b hR hF hRF hFar hY x
  let W := ambientBoundedMultiplier f hf hB
  have hU : (inner ℂ u (W u)).re =
      ∑ s : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖u s x‖ ^ 2 := by
    rw [ambientMultiplier_diag_eq_realIntegral f hf hB u]
    refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
    filter_upwards [hSupp s] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell r c σ
    · exact congrArg (fun t : ℝ => t * ‖u s x‖ ^ 2)
        (assignedFragmentPairClippedCross_eq_on_cell m Y ν c σ a b hr hCell)
    · simp only [hx hCell, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have hNorm : ‖phase • v‖ = 1 := by rw [norm_smul, hPhaseNorm, hv, one_mul]
  have hCompare := abs_ambientMultiplier_diag_sub_le f hf hB u (phase • v) hu hNorm
  have hPhase : inner ℂ (phase • v) (W (phase • v)) = inner ℂ v (W v) := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hPhaseNorm, one_pow, Complex.ofReal_one, one_mul]
  change |(inner ℂ (phase • v) (W (phase • v))).re - (inner ℂ u (W u)).re| ≤ _ at hCompare
  rw [hPhase, hU, ambientMultiplier_diag_eq_realIntegral f hf hB v] at hCompare
  exact hCompare

end Isomerization
