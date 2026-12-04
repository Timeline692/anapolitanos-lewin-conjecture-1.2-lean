import Isomerization.ClosePairNeutralThreshold
import Isomerization.MultiClusterPhysicalShellEntry

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The induced pair threshold is the neutral fragment sum for the
reindexed internal shapes whenever neutrality minimizes the full
allocation sum. Fragment translations do not enter the comparison. -/
theorem fragmentThreshold_closePairShapeRestriction_eq_neutral_of_optimal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) {a b : ι} (hab : a ≠ b)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (Y : Configuration m) (c : ι → Spatial)
    (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {a, b}
    let σ := nuclearSubsetInsertLabel m ν a {b}
    ∀ (ρ : ∀ u : Bool, Fin (nuclearFragment M σ u).nuclei ≃
        Fin (nuclearFragment m ν (closePairFragmentLabel a b u)).nuclei),
      (∀ u j, nuclearFragmentEmbedding m ν (closePairFragmentLabel a b u) (ρ u j) =
        nuclearSubsetInsertEmbedding m ν a {b} u j) →
      let Z := closePairShapeRestriction m ν a b ρ Q
      fragmentThreshold (nuclearFragment M σ) Z M.electrons =
        fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
        fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons := by
  intro M σ ρ hρ Z
  let W := nuclearSubsetConfiguration m Y ν {a, b}
  have hFull (j : ι) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) k =
        fragmentGroundEnergy (nuclearFragment m ν j) (Q j) k := by
    rw [hY j, fragmentGroundEnergy_translate]
  have hPart (u : Bool) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment M σ u) (nuclearFragmentConfiguration M W σ u) k =
        fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k := by
    have h := closePairShapeRestriction_layout m ν a b ρ hρ Q Y c hY u
    change nuclearFragmentConfiguration M W σ u =
      translate (nuclearFragment M σ u) (c (closePairFragmentLabel a b u)) (Z u) at h
    rw [h, fragmentGroundEnergy_translate]
  have hOptY (p : ElectronAllocation ι m.electrons) :
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j)
        (nuclearFragment m ν j).electrons) ≤
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (p.val j) := by
    simp only [hFull]
    exact hOpt.trans_le (dissociationThreshold_le_allocation _ _ p)
  have hThreshold := fragmentThreshold_closePair_eq_neutral_of_full_neutral_optimal m Y ν hab hOptY
  change fragmentThreshold (nuclearFragment M σ) (nuclearFragmentConfiguration M W σ) M.electrons =
    fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
      (nuclearFragment m ν a).electrons +
    fragmentGroundEnergy (nuclearFragment m ν b) (nuclearFragmentConfiguration m Y ν b)
      (nuclearFragment m ν b).electrons at hThreshold
  simpa only [fragmentThreshold, hPart, hFull] using hThreshold

end Isomerization
