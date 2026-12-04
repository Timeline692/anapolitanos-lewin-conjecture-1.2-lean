import Isomerization.MultiClusterBoundaryMerge
import Isomerization.OptimalAllocationChargeCases
import Isomerization.GroundMixedNeutralRayBinding

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9500000 in
/-- A strictly neutral allocation and any two distinct labelled clusters
give strict binding approximants to the original boundary point, even
when there are additional spectator clusters. -/
theorem multiClusterBoundary_mem_strictClosure_of_strictlyNeutral
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (a b : NuclearClusterIndex x) (hab : a ≠ b) :
    let ν := nuclearClusterLabel x
    (∀ p : ElectronAllocation (NuclearClusterIndex x) m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m ν) Q m.electrons}) := by
  intro ν hStrict
  classical
  let q := neutralFragmentAllocation m ν
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  have hOpt := dissociationThreshold_eq_of_strict_allocation
    (fun d k => fragmentGroundEnergy (nuclearFragment m ν d) (Q d) k) m.electrons q hStrict
  apply multiClusterBoundary_mem_strictClosure_of_inducedPair_rayBinding x Q hQ a b hab q hOpt
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  have hNuc (u : Bool) : 0 < (nuclearFragment M σ u).nuclei := by
    have hCard := Fintype.card_congr (ρ u)
    simp only [Fintype.card_fin] at hCard
    rw [hCard]
    let d := closePairFragmentLabel a b u
    exact Finset.card_pos.mpr ⟨d.out, (mem_nuclearFragmentIndices _ _ _ _).mpr (nuclearClusterLabel_out d)⟩
  have hNeutral := closePairShapeRestriction_strictNeutral_of_full m ν Q hab hStrict ρ hρ
  obtain ⟨e, R, _, hBinding⟩ := exists_groundEnergy_lt_neutralFragmentSum_on_unrotated_ray
    M σ Z (hNuc false) (hNuc true) hNeutral
  refine ⟨ρ, hρ, e, R, fun W c r hr hSep hY₁ hY₂ => ?_⟩
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons =
      q.val (closePairFragmentLabel a b u) :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hCount : M.electrons = q.val a + q.val b := nuclearSubsetPair_electrons_eq m ν hab
  have hBind := hBinding W c r hr hSep (fun u => by
    cases u
    · exact hY₁
    · exact hY₂)
  rw [← hCount, fragmentGroundEnergy_neutral]
  simpa only [Fintype.sum_bool, hCharge, closePairFragmentLabel, add_comm] using hBind

end Isomerization
