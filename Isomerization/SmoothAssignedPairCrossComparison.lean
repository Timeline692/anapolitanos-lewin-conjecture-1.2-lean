import Isomerization.AssignedPairCrossSpectatorContraction
import Isomerization.AssignedPairInducedCross
import Isomerization.AmbientProductBallCutoff

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The same smooth cutoff used by the pair expansion, applied only to
the two active blocks in the original three-fragment coordinates. -/
def nestedActivePairScaledCutoff (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (c₁ c₂ : Spatial) (K : ℝ) (x : Positions n) : ℝ :=
  scaledProductBallCutoff (fun _ => c₁) K (electronicClusterFinSplit T (electronicClusterFinSplit S x).1).1 *
    scaledProductBallCutoff (fun _ => c₂) K (electronicClusterFinSplit S x).2

theorem measurable_nestedActivePairScaledCutoff (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (c₁ c₂ : Spatial) (K : ℝ) : Measurable (nestedActivePairScaledCutoff S T c₁ c₂ K) :=
  ((scaledProductBallCutoff_contDiff _ _).continuous.measurable.comp
    ((electronicClusterFinSplit T).measurable.comp (electronicClusterFinSplit S).measurable.fst).fst).mul
      ((scaledProductBallCutoff_contDiff _ _).continuous.measurable.comp (electronicClusterFinSplit S).measurable.snd)

theorem abs_nestedActivePairScaledCutoff_le_one (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (c₁ c₂ : Spatial) (K : ℝ) (x : Positions n) :
    |nestedActivePairScaledCutoff S T c₁ c₂ K x| ≤ 1 := by
  rw [nestedActivePairScaledCutoff, abs_mul]
  exact (mul_le_mul (scaledProductBallCutoff_norm_le_one _ _ _)
    (scaledProductBallCutoff_norm_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [Fintype ι] [DecidableEq ι] in
theorem nestedActivePairScaledCutoff_eq_one_on_cell (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    {K s : ℝ} (hK : 0 < K) (hs : s ≤ K / 16) {x : Positions n} (hx : x ∈ clusterAssignmentCell s c σ) :
    nestedActivePairScaledCutoff S T (c a) (c b) K x = 1 := by
  unfold nestedActivePairScaledCutoff
  rw [scaledProductBallCutoff_one _ _ hK, scaledProductBallCutoff_one _ _ hK, one_mul]
  · intro i
    let j := (clusterOutsideIndex S).symm i
    have hPos := electronicClusterFinSplit_right S x j
    rw [show clusterOutsideIndex S j = i from Equiv.apply_symm_apply _ _] at hPos
    have h := (hx j.val).le.trans hs
    rwa [hThird j, ← hPos] at h
  · intro i
    let j := (clusterInsideIndex T).symm i
    let k := (clusterInsideIndex S).symm j.val
    have hPos₁ := electronicClusterFinSplit_left T (electronicClusterFinSplit S x).1 j
    have hPos₂ := electronicClusterFinSplit_left S x k
    rw [show clusterInsideIndex T j = i from Equiv.apply_symm_apply _ _] at hPos₁
    rw [show clusterInsideIndex S k = j.val from Equiv.apply_symm_apply _ _] at hPos₂
    have h := (hx k.val).le.trans hs
    rwa [show σ k.val = a from hActive j, ← hPos₁.trans hPos₂] at h

def smoothAssignedPairCross (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card)) (R K : ℝ) (x : Positions n) : ℝ :=
  assignedFragmentPairClippedCross m Y ν R c σ a b x *
    nestedActivePairScaledCutoff S T (c a) (c b) K x ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_smoothAssignedPairCross (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card)) (R K : ℝ) :
    Measurable (smoothAssignedPairCross m Y ν c σ a b S T R K) :=
  (measurable_assignedFragmentPairClippedCross m Y ν R c σ a b).mul
    ((measurable_nestedActivePairScaledCutoff S T (c a) (c b) K).pow_const _)

theorem abs_smoothAssignedPairCross_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card)) (K : ℝ)
    {R F : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (x : Positions n) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    |smoothAssignedPairCross m Y ν c σ a b S T R K x| ≤ (2 / F) * A a * A b := by
  intro A
  let t := nestedActivePairScaledCutoff S T (c a) (c b) K x
  have ht : |t| ≤ 1 := abs_nestedActivePairScaledCutoff_le_one S T (c a) (c b) K x
  have ht₂ : t ^ (2 : ℕ) ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hBound := abs_assignedFragmentPairClippedCross_le m Y ν c σ a b hR hF hRF hFar hY x
  change |assignedFragmentPairClippedCross m Y ν R c σ a b x * t ^ (2 : ℕ)| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
  exact ((mul_le_mul_of_nonneg_left ht₂ (abs_nonneg _)).trans_eq (mul_one _)).trans hBound

open private abs_ambientMultiplier_diag_sub_le ambientMultiplier_diag_eq_realIntegral
  from Isomerization.AssignedPairCrossComparison in
set_option maxHeartbeats 6500000 in
/-- The smooth physical weight equals the uncut interaction on the old
occupied cells if the old radius is at most one sixteenth of the cutoff
scale. The new state is compared in its original normalized coordinates. -/
theorem abs_smoothAssignedPairCrossExpectation_sub_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    {R F K s : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hK : 0 < K) (hs : s ≤ K / 16) (hsR : s ≤ R)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u v : FermionAmbientL2 n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hSupp : ∀ t : Spins n, ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell s c σ → u t x = 0) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let B := (2 / F) * A a * A b
    |(∑ t : Spins n, ∫ x, smoothAssignedPairCross m Y ν c σ a b S T R K x * ‖v t x‖ ^ 2) -
      (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖u t x‖ ^ 2)| ≤
      2 * B * ‖v - u‖ := by
  intro A B
  let f := smoothAssignedPairCross m Y ν c σ a b S T R K
  have hf : AEStronglyMeasurable f (volume : Measure (Positions n)) :=
    (measurable_smoothAssignedPairCross m Y ν c σ a b S T R K).aestronglyMeasurable
  have hB (x : Positions n) : ‖f x‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using abs_smoothAssignedPairCross_le m Y ν c σ a b S T K hR hF hRF hFar hY x
  have hOld : (∑ t : Spins n, ∫ x, f x * ‖u t x‖ ^ 2) =
      ∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖u t x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => integral_congr_ae ?_
    filter_upwards [hSupp t] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell s c σ
    · dsimp only [f, smoothAssignedPairCross]
      rw [assignedFragmentPairClippedCross_eq_on_cell m Y ν c σ a b hsR hCell,
        nestedActivePairScaledCutoff_eq_one_on_cell S T c σ a b hActive hThird hK hs hCell, one_pow, mul_one]
    · simp only [hx hCell, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  have h := abs_ambientMultiplier_diag_sub_le f hf hB u v hu hv
  rw [ambientMultiplier_diag_eq_realIntegral f hf hB v, ambientMultiplier_diag_eq_realIntegral f hf hB u, hOld] at h
  exact h

end Isomerization
