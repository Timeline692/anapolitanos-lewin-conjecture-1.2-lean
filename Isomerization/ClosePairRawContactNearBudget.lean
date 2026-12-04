import Isomerization.ClosePairReferenceLower
import Isomerization.ClosePairGroupReindex
import Isomerization.ClosePairSpectatorNearExpectation
import Isomerization.ClosePairCompactShapes

open MeasureTheory
open scoped BigOperators ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

set_option maxRecDepth 11000 in
set_option maxHeartbeats 8500000 in
/-- The actual near interaction at the strict three-fragment contact is at
most inverse sixteenth. The old pair and the unused far interaction both
use the long separation, while the independent spectator is bounded below
by its exact isolated ground energy. -/
theorem closePairRawContact_nearExpectation_le_inverseSixteenth
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b k : ι} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hAll : ∀ i, i = a ∨ i = b ∨ i = k) (g : ι → Bool) (hg : ∀ j, g j = true ↔ j = k)
    (z : ℝ) (hz : 1 ≤ z) (hDist : z ≤ dist (c a) (c k))
    (hFar : z ^ (16 : ℕ) / 2 ≤ dist (c b) (c k))
    (hOld : z ^ (16 : ℕ) ≤ dist (c a) (c b))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ z / 32) :
    let S := electronicRegionIndices (some ∘ (g ∘ σ)) false
    let M := nuclearSubset m ν {a, b}
    let W := nuclearSubsetConfiguration m Y ν {a, b}
    let τ := nuclearSubsetInsertLabel m ν a {b}
    let cd (j : Bool) := c (closePairFragmentLabel a b j)
    let N := nuclearFragment m ν k
    let Z := nuclearFragmentConfiguration m Y ν k
    (∀ j, dist (W.val j) (cd (τ j)) ≤ z / 32) →
    ∀ (q : ElectronAllocation Bool S.card) (old : FermionFormCore S.card) (u : Spinor S.card)
      (v : FermionFormCore (n - S.card)),
      (∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) → mass u = 1 → mass v.val = 1 →
      mass old.val = 1 →
      (∀ t x, old.val t x ≠ 0 → x ∈ clusterOccupationSector (z / 32) cd q) →
      fragmentEnergyForm M W S.card u = fragmentEnergyForm M W S.card old.val →
      let ψ := clusterProduct S u v.val
      (∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell (z / 32) c σ) →
      unnormalizedFragmentEnergyForm m Y n ψ ≤ clusterOccupationThreshold M W τ q +
        fragmentGroundEnergy N Z (n - S.card) →
      let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
      (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a k * ‖ψ t x‖ ^ 2) ≤
        (16 * (S.card : ℝ) * (M.electrons : ℝ) + 4 * A b * A k) / z ^ (16 : ℕ) := by
  intro S M W τ cd N Z hNucOld q old u v hu huM hvM hOldM hSuppOld hEnergyOld ψ hSupp hFull A
  have hzPos : 0 < z := zero_lt_one.trans_le hz
  have hScale : z ≤ z ^ (16 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ (16 : ℕ))
  have hEnergy := nearPairExpectation_le_groupedSpectator_energy m Y ν σ c hab hak hbk hAll g hg
    (R := z / 32) (dNear := z) (dFar := z ^ (16 : ℕ) / 2) hzPos (by positivity)
    (by linarith only [hzPos]) (by linarith only [hScale, hzPos]) hDist hFar hNuc
    u v.val hu v.property.2 huM hvM hSupp
  dsimp only at hEnergy
  obtain ⟨hAB, hC⟩ := fragmentEnergyForm_groupedSpectator_eq_induced m Y ν hak hbk hAll g hg
  rw [hAB u, hC v.val, hEnergyOld] at hEnergy
  have hABlower := fragmentEnergyForm_ge_closePair_reference_threshold M W τ cd q
    (show 0 < z ^ (16 : ℕ) by positivity) (show z / 32 ≤ z ^ (16 : ℕ) / 16 by linarith only [hzPos, hScale])
    hOld hNucOld old hOldM hSuppOld
  have hClower := fragmentGroundEnergy_le_trial N Z (show testState v.val from
    ⟨v.property.1, v.property.2, hvM⟩)
  change (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a k * ‖ψ t x‖ ^ 2) ≤
    (16 * (S.card : ℝ) * (M.electrons : ℝ) + 4 * A b * A k) / z ^ (16 : ℕ)
  rw [add_div]
  have hFarScale : (2 / (z ^ (16 : ℕ) / 2)) * A b * A k = 4 * A b * A k / z ^ (16 : ℕ) := by ring
  change _ ≤ unnormalizedFragmentEnergyForm m Y n ψ - fragmentEnergyForm M W S.card old.val -
    fragmentEnergyForm N Z (n - S.card) v.val + 2 / (z ^ (16 : ℕ) / 2) * A b * A k at hEnergy
  rw [hFarScale] at hEnergy
  linarith only [hEnergy, hABlower, hClower, hFull]

end Isomerization
