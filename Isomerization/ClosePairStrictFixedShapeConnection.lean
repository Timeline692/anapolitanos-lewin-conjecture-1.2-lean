import Isomerization.TwoClusterStrictFixedShapeClassification
import Isomerization.ClosePairNeutralOptimalShapes
import Isomerization.MultiClusterFixedShapeBinding

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8200000 in
/-- If the all-neutral allocation is optimal, the induced pair has the
sum of its two neutral fragment energies as its threshold. Its actual
strict sublevel connects sufficiently distant fixed-shape pair layouts,
including when the induced pair also has an optimal ionic allocation. -/
theorem exists_closePair_strict_fixedShape_connection_of_neutral_optimal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {a, b}
    let σ := nuclearSubsetInsertLabel m ν a {b}
    let E := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    ∃ ρ : ∀ u : Bool, Fin (nuclearFragment M σ u).nuclei ≃
        Fin (nuclearFragment m ν (closePairFragmentLabel a b u)).nuclei,
      (∀ u j, nuclearFragmentEmbedding m ν (closePairFragmentLabel a b u) (ρ u j) =
        nuclearSubsetInsertEmbedding m ν a {b} u j) ∧
      let Z := closePairShapeRestriction m ν a b ρ Q
      fragmentThreshold (nuclearFragment M σ) Z M.electrons = E ∧
      TwoClusterStrictFixedShapeConnection M σ Z E := by
  intro M σ E
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  obtain ⟨L, _, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  obtain ⟨c, hc⟩ := exists_pairwise_separated_labelled_centres (ι := ι) L
  obtain ⟨Y, hY⟩ := hLayout c hc
  let W := nuclearSubsetConfiguration m Y ν {a, b}
  have hNuc (u : Bool) : 0 < (nuclearFragment M σ u).nuclei := by
    have hCard := Fintype.card_congr (ρ u)
    simp only [Fintype.card_fin] at hCard
    rw [hCard]
    obtain ⟨j, hj⟩ := hν (closePairFragmentLabel a b u)
    exact Finset.card_pos.mpr ⟨j, (mem_nuclearFragmentIndices _ _ _ _).mpr hj⟩
  have hσ (u : Bool) : ∃ j, σ j = u :=
    ⟨nuclearFragmentEmbedding M σ u ⟨0, hNuc u⟩, nuclearFragmentEmbedding_label M σ u _⟩
  have hThreshold' : fragmentThreshold (nuclearFragment M σ) Z M.electrons = E :=
    fragmentThreshold_closePairShapeRestriction_eq_neutral_of_optimal m ν hab Q Y c hY hOpt ρ hρ
  have hConn := exists_twoCluster_strict_fixedShape_connection_at_threshold M σ hσ Z W
  exact ⟨ρ, hρ, hThreshold', hThreshold' ▸ hConn⟩

/-- Restriction of the labelled full configurations gives an actual
strict path in the isolated pair, between its original endpoints. -/
theorem exists_closePair_strict_connection_for_full_layouts_of_neutral_optimal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {a, b}
    let E := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    ∃ L : ℝ, ∀ (Y W : Configuration m) (c d : ι → Spatial),
      L ≤ dist (c a) (c b) → L ≤ dist (d a) (d b) →
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q → (W, d) ∈ fixedShapeCentreLayouts m ν Q →
      groundEnergy M (nuclearSubsetConfiguration m Y ν {a, b}) < E →
      groundEnergy M (nuclearSubsetConfiguration m W ν {a, b}) < E →
      JoinedIn {Z | groundEnergy M Z < E} (nuclearSubsetConfiguration m Y ν {a, b})
        (nuclearSubsetConfiguration m W ν {a, b}) := by
  intro M E
  obtain ⟨ρ, hρ, _, hConn⟩ := exists_closePair_strict_fixedShape_connection_of_neutral_optimal m ν hν Q hab hOpt
  obtain ⟨L, hL⟩ := hConn
  refine ⟨L, fun Y W c d hc hd hY hW hEY hEW => ?_⟩
  let C (u : Bool) := c (closePairFragmentLabel a b u)
  let D (u : Bool) := d (closePairFragmentLabel a b u)
  exact hL (nuclearSubsetConfiguration m Y ν {a, b}) (nuclearSubsetConfiguration m W ν {a, b}) C D
    (by simpa only [C, closePairFragmentLabel, dist_comm] using hc)
    (by simpa only [D, closePairFragmentLabel, dist_comm] using hd)
    (closePairShapeRestriction_layout m ν a b ρ hρ Q Y c hY)
    (closePairShapeRestriction_layout m ν a b ρ hρ Q W d hW) hEY hEW

end Isomerization
