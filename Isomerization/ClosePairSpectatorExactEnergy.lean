import Isomerization.ClosePairSpectatorCrossField

open MeasureTheory
open scoped BigOperators ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

open private sum_integral_clusterSplit clusterCrossDensity from Isomerization.ClusterProductEnergy in
set_option maxHeartbeats 6900000 in
/-- The actual raw correlated pair/spectator product energy is the sum of
its two isolated energies and the exact spectator fine field expectation. -/
theorem unnormalizedFragmentEnergyForm_groupedSpectator_eq_field
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (g : ι → Bool) (hg : ∀ b, g b = true ↔ b = a) :
    let μ := g ∘ ν
    let τ := g ∘ σ
    let S := electronicRegionIndices (some ∘ τ) false
    ∀ (u : Spinor S.card) (v : Spinor (n - S.card)),
      (∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) →
      (∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)) →
      mass u = 1 → mass v = 1 →
      let ψ := clusterProduct S u v
      unnormalizedFragmentEnergyForm m Y n ψ =
        fragmentEnergyForm (nuclearFragment m μ false) (nuclearFragmentConfiguration m Y μ false) S.card u +
        fragmentEnergyForm (nuclearFragment m μ true) (nuclearFragmentConfiguration m Y μ true) (n - S.card) v +
        ∑ t : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x a * ‖ψ t x‖ ^ 2 := by
  intro μ τ S u v hu hv huMass hvMass ψ
  have hCross : clusterCrossFormExpectation m Y μ S u v =
      ∑ t : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x a * ‖ψ t x‖ ^ 2 := by
    symm
    rw [sum_integral_clusterSplit S]
    unfold clusterCrossFormExpectation
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [← assignedClusterCrossPotential_groupedSpectator_eq_field m Y ν σ a g hg,
      assignedClusterCrossPotential_bool_eq_clusterCrossCoulomb,
      MeasurableEquiv.apply_symm_apply]
    change _ * ‖clusterProduct S u v ((electronicClusterSpinSplit S).symm (s, t))
      ((electronicClusterFinSplit S).symm p)‖ ^ 2 = _
    rw [clusterProduct_split_apply]
    simp only [clusterCrossDensity, norm_mul, mul_pow]
    ring
  change unnormalizedFragmentEnergyForm m Y n (clusterProduct S u v) = _
  rw [unnormalizedFragmentEnergyForm_clusterProduct m Y μ S u v hu hv, huMass, hvMass,
    mul_one, one_mul, hCross]
  simp only [unnormalizedFragmentEnergyForm, fragmentEnergyForm, huMass, hvMass, mul_one]
  ring

end Isomerization
