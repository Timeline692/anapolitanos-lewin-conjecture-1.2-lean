import Isomerization.ClosePairNeutralOptimalShapes
import Isomerization.ClosePairNeutralSupportedReference
import Isomerization.MultiClusterFixedShapeBinding

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- Original labels and shapes determine a strictly bound isolated
neutral pair reference ray at each sufficiently large prescribed scale.
No condition on the spectator positions is needed for the isolated
pair bound. -/
theorem exists_inducedClosePair_neutral_reference_ray
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) (κ : ℝ) (hκ : 0 < κ) :
    let M := nuclearSubset m ν {a, b}
    let σ := nuclearSubsetInsertLabel m ν a {b}
    let E := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    ∃ δ T : ℝ, 0 < δ ∧ 1 ≤ T ∧ ∀ z ≥ T,
      ∃ e : {e : Spatial // ‖e‖ = 1},
        ∀ (Y : Configuration m) (c : ι → Spatial),
          (Y, c) ∈ fixedShapeCentreLayouts m ν Q → c b - c a = z ^ (16 : ℕ) • e.val →
          let P := nuclearSubsetConfiguration m Y ν {a, b}
          (∃ u ∈ closedDirichletFormDomain (clusterOccupationSector (4 * (κ * z))
              (fun u : Bool => c (closePairFragmentLabel a b u)) (neutralFragmentAllocation M σ)),
            closedMass u = 1 ∧ closedFragmentEnergyForm M P M.electrons u < E - δ / z ^ (96 : ℕ)) ∧
          groundEnergy M P < E - δ / z ^ (96 : ℕ) := by
  intro M σ E
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  obtain ⟨L, _, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  obtain ⟨c₀, hC₀⟩ := exists_pairwise_separated_labelled_centres (ι := ι) L
  obtain ⟨Y₀, hY₀⟩ := hLayout c₀ hC₀
  have hNuc (u : Bool) : 0 < (nuclearFragment M σ u).nuclei := by
    have hCard := Fintype.card_congr (ρ u)
    simp only [Fintype.card_fin] at hCard
    rw [hCard]
    obtain ⟨j, hj⟩ := hν (closePairFragmentLabel a b u)
    exact Finset.card_pos.mpr ⟨j, (mem_nuclearFragmentIndices _ _ _ _).mpr hj⟩
  have hE : fragmentThreshold (nuclearFragment M σ) Z M.electrons = E :=
    fragmentThreshold_closePairShapeRestriction_eq_neutral_of_optimal m ν hab Q Y₀ c₀ hY₀ hOpt ρ hρ
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons =
      (nuclearFragment m ν (closePairFragmentLabel a b u)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hEnergy (u : Bool) (k : ℕ) : fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k =
      fragmentGroundEnergy (nuclearFragment m ν (closePairFragmentLabel a b u)) (Q (closePairFragmentLabel a b u)) k :=
    (fragmentGroundEnergy_reindex_nuclei _ _ (Z u) (Q (closePairFragmentLabel a b u)) (ρ u)
      (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  have hPairOpt : fragmentThreshold (nuclearFragment M σ) Z M.electrons =
      ∑ u, fragmentGroundEnergy (nuclearFragment M σ u) (Z u) (nuclearFragment M σ u).electrons := by
    simp only [Fintype.sum_bool, hEnergy, hCharge, closePairFragmentLabel, hE, E, add_comm]
  obtain ⟨δ, T, hδ, hT, hRay⟩ := exists_closePair_neutral_supported_reference M σ Z
    (hNuc false) (hNuc true) κ hκ hPairOpt
  refine ⟨δ, T, hδ, hT, fun z hz => ?_⟩
  obtain ⟨e, hDir⟩ := hRay z hz
  refine ⟨e, ?_⟩
  intro Y c hY hSep P
  obtain ⟨u, hu, hm, hU⟩ := hDir P (fun u => c (closePairFragmentLabel a b u)) hSep
    (closePairShapeRestriction_layout m ν a b ρ hρ Q Y c hY)
  have hU' : closedFragmentEnergyForm M P M.electrons u < E - δ / z ^ (96 : ℕ) := by
    rwa [hE] at hU
  have hBounds := fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh M P hu
    (hm.symm ▸ zero_lt_one)
  have hRayleigh := hBounds.2
  rw [hm, div_one] at hRayleigh
  have hGround := hBounds.1
  rw [fragmentGroundEnergy_neutral] at hGround
  exact ⟨⟨u, hu, hm, hU'⟩, (hGround.trans hRayleigh).trans_lt hU'⟩

end Isomerization
