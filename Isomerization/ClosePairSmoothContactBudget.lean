import Isomerization.ClosePairContactErrorBudget
import Isomerization.SmoothClosePairSpectatorCrossComparison

open MeasureTheory Set
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

set_option maxHeartbeats 6500000 in
/-- The old raw energy bound and the two physical projection defects give
the inverse-seventh smooth expectation needed by the same-point neutral
dispersion argument. The old support fits the contact cutoff plateau. -/
theorem smoothAssignedPairCross_contact_le_inverseSeventh
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    {r : ℝ} (hr : 1 ≤ r) (hFar : r ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 32)
    (u u' : FermionAmbientL2 S.card) (v v' : FermionAmbientL2 (n - S.card))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    {L : Set (Positions S.card)} {B : Set (Positions (n - S.card))}
    (hL : ∀ t : Spins S.card, ∀ᵐ x : Positions S.card ∂volume, x ∉ L → u t x = 0)
    (hB : ∀ t : Spins (n - S.card), ∀ᵐ x : Positions (n - S.card) ∂volume, x ∉ B → v t x = 0)
    (hCell : ∀ x, (electronicClusterFinSplit S x).1 ∈ L → (electronicClusterFinSplit S x).2 ∈ B →
      x ∈ clusterAssignmentCell (r / 32) c σ)
    {C₀ C₁ C₂ : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂)
    (huGap : ‖u' - u‖ ≤ 2 * Real.sqrt (C₁ / r ^ (16 : ℕ)))
    (hvGap : ‖v' - v‖ ≤ 2 * Real.sqrt (C₂ / r ^ (96 : ℕ))) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let U := spinorAmbientProduct S u v
    let V := spinorAmbientProduct S u' v'
    (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖U t x‖ ^ 2) ≤ C₀ / r ^ (16 : ℕ) →
    (∑ t : Spins n, ∫ x, smoothAssignedPairCross m Y ν c σ a b S T (r / 10) (8 * (r / 10)) x * ‖V t x‖ ^ 2) ≤
      (C₀ + 2 * (4 * A a * A b) * (Real.sqrt C₁ + Real.sqrt C₂)) * r⁻¹ ^ (7 : ℕ) := by
  intro A U V hOld
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  have hComp := abs_smoothAssignedPairCrossExpectation_spinorAmbientProduct_sub_le m Y ν c σ a b S T hActive hThird
    (R := r / 10) (F := r) (K := 8 * (r / 10)) (s := r / 32) (by positivity) hrPos
    (by linarith only [hrPos]) hFar (by positivity) (by linarith only [hrPos]) (by linarith only [hrPos])
    (fun j => (hY j).trans (by linarith only [hrPos])) u u' v v' hu hu' hv hv' hL hB hCell
  let C := 4 * A a * A b
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  have hFactor : 2 * ((2 / r) * A a * A b) = C / r := by dsimp only [C]; ring
  dsimp only at hComp
  change _ ≤ 2 * ((2 / r) * A a * A b) * (‖u' - u‖ + ‖v' - v‖) at hComp
  rw [hFactor] at hComp
  exact closePair_smoothContact_error_le_inverseSeventh hr h₀ hC h₁ h₂ hOld
    (hComp.trans (mul_le_mul_of_nonneg_left (add_le_add huGap hvGap) (div_nonneg hC hrPos.le)))

end Isomerization
