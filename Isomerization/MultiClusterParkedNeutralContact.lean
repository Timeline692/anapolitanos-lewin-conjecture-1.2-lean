import Isomerization.MultiClusterContactSpectatorParking
import Isomerization.MultiClusterNeutralContactPair

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 5000000 in
/-- A buffered all-neutral contact can keep its exact isolated pair,
move the spectators to prescribed distant sites in the molecular strict
sublevel, and retain both the isolated pair and correlated trial margins. -/
theorem uniform_parkedNeutralContact_below_threshold
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {γ : ℝ} (hγ : 0 < γ) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ S : ℝ, 4 ≤ S ∧ ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      ∀ (a b : ι), a ≠ b → dist (c a) (c b) ≤ 2 * s →
      (Pairwise fun i j => s / 2 ≤ dist (c i) (c j)) →
      (∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
        s ^ (24 : ℕ) / 4 ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ 4 * Real.sqrt s) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∀ j, ((nuclearFragment m ν j).electrons : ℝ) - q.val j = 0) →
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E →
      ∀ u : closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) c q),
      closedMass u.val = 1 → closedFragmentEnergyForm m Y m.electrons u.val < E - γ / s ^ (6 : ℕ) →
      ∀ target : SpectatorOutsidePairIndex a b → Spatial,
      let H := s ^ (24 : ℕ) / 16
      (∀ k, 3 * H ≤ dist (target k) (c a)) →
      (Pairwise fun i j => 2 * H ≤ dist (target i) (target j)) →
      let d := spectatorCentreLayout c a b target
      ∃ W : Configuration m,
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧ d a = c a ∧ d b = c b ∧
        nuclearSubsetConfiguration m W ν {a, b} = nuclearSubsetConfiguration m Y ν {a, b} ∧
        (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < E} Y W ∧
        (let M := nuclearSubset m ν {a, b}
         let P := nuclearSubsetConfiguration m W ν {a, b}
         let σ := nuclearSubsetInsertLabel m ν a {b}
         groundEnergy M P <
           fragmentThreshold (nuclearFragment M σ) (nuclearFragmentConfiguration M P σ) M.electrons -
           γ / (2 * s ^ (6 : ℕ))) ∧
        ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
          closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v <
            E - (γ / 2) / s ^ (6 : ℕ) := by
  intro E
  obtain ⟨S₀, hS₀, hPair⟩ := uniform_neutral_powerContact_isolatedPair_below_threshold m ν Q hγ
  obtain ⟨S₁, _, hPark⟩ := uniform_contactPair_spectator_parking_of_buffer m ν Q hγ
  refine ⟨max S₀ S₁, hS₀.trans (le_max_left _ _), ?_⟩
  intro s hs Y c hShape a b hab hNear hSep hFar hNuc q hNeutral hOpt u hm hEnergy
    target H hTargetCore hTargetPair d
  have hPairMargin := hPair s ((le_max_left _ _).trans hs) Y c hShape a b hab hNear hFar hNuc
    q hNeutral hOpt u.val u.property hm hEnergy
  obtain ⟨W, hWShape, ha, hb, hCore, hWNuc, hPath, hRetained⟩ :=
    hPark s ((le_max_right _ _).trans hs) Y c hShape a b hab hNear hSep hFar hNuc
      q u hm E hEnergy target hTargetCore hTargetPair
  refine ⟨W, hWShape, ha, hb, hCore, hWNuc, hPath, ?_, hRetained⟩
  dsimp only
  rw [hCore]
  exact hPairMargin

end Isomerization
