import Isomerization.SmoothAssignedPairCrossComparison
import Isomerization.ClosePairSpectatorCrossComparison

open MeasureTheory Set
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

open private norm_spinorAmbientProduct_of_unit norm_spinorAmbientProduct_sub_le
  spinorAmbientProduct_ae_zero_of_support from Isomerization.ClosePairSpectatorCrossComparison in
set_option maxHeartbeats 5000000 in
/-- The old pair and independent spectator have separate normalized errors.
Their exact pair-selective Coulomb expectation transfers to the smooth
expectation of the two replacements with the sum of these norm errors. -/
theorem abs_smoothAssignedPairCrossExpectation_spinorAmbientProduct_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    {R F K s : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hK : 0 < K) (hs : s ≤ K / 16) (hsR : s ≤ R)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u u' : FermionAmbientL2 S.card) (v v' : FermionAmbientL2 (n - S.card))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    {L : Set (Positions S.card)} {B : Set (Positions (n - S.card))}
    (hL : ∀ t : Spins S.card, ∀ᵐ x : Positions S.card ∂volume, x ∉ L → u t x = 0)
    (hB : ∀ t : Spins (n - S.card), ∀ᵐ x : Positions (n - S.card) ∂volume, x ∉ B → v t x = 0)
    (hCell : ∀ x, (electronicClusterFinSplit S x).1 ∈ L → (electronicClusterFinSplit S x).2 ∈ B →
      x ∈ clusterAssignmentCell s c σ) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let C := (2 / F) * A a * A b
    let U := spinorAmbientProduct S u v
    let V := spinorAmbientProduct S u' v'
    |(∑ t : Spins n, ∫ x, smoothAssignedPairCross m Y ν c σ a b S T R K x * ‖V t x‖ ^ 2) -
      (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖U t x‖ ^ 2)| ≤
      2 * C * (‖u' - u‖ + ‖v' - v‖) := by
  intro A C U V
  have hNorm : ‖V - U‖ ≤ ‖u' - u‖ + ‖v' - v‖ := by
    simpa only [U, V, hu, hv', mul_one, one_mul] using norm_spinorAmbientProduct_sub_le S u u' v v'
  have hCompare := abs_smoothAssignedPairCrossExpectation_sub_le m Y ν c σ a b S T hActive hThird
    hR hF hRF hFar hK hs hsR hY U V (norm_spinorAmbientProduct_of_unit S u v hu hv)
    (norm_spinorAmbientProduct_of_unit S u' v' hu' hv')
    (spinorAmbientProduct_ae_zero_of_support S u v hL hB hCell)
  exact hCompare.trans (mul_le_mul_of_nonneg_left hNorm (by dsimp only [C, A]; positivity))

end Isomerization
