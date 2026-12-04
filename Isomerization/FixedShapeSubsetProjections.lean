import Isomerization.MultiClusterSubsetSpectatorPathLift
import Isomerization.MultiClusterFixedShapeBinding

open Set

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 4200000 in
/-- Replacing only the spectator positions in a fixed-shape
configuration keeps the original fragment and nucleus labels. -/
theorem fixedShapeCentreLayouts_of_nuclearSubsetProjections
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {Y W : Configuration m} {c d : ι → Spatial} (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (hCore : nuclearSubsetConfiguration m W ν A = nuclearSubsetConfiguration m Y ν A)
    (hCentres : ∀ j ∈ A, d j = c j)
    (hSpectator : ∀ j : NuclearSubsetSpectator A, nuclearFragmentConfiguration m W ν j.val =
      translate (nuclearFragment m ν j.val) (d j.val) (Q j.val)) :
    (W, d) ∈ fixedShapeCentreLayouts m ν Q := by
  intro j
  change nuclearFragmentConfiguration m W ν j = translate (nuclearFragment m ν j) (d j) (Q j)
  by_cases hj : j ∈ A
  · have hYj : nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j) := hY j
    rw [hCentres j hj, ← hYj]
    apply Subtype.ext
    funext k
    let i := nuclearFragmentEmbedding m ν j k
    have hi : i ∈ Set.range (nuclearSubsetEmbedding m ν A) := by
      rw [nuclearSubsetEmbedding_range]
      change ν (nuclearFragmentEmbedding m ν j k) ∈ A
      rwa [nuclearFragmentEmbedding_label m ν j k]
    obtain ⟨l, hl⟩ := hi
    have hCoord := congrArg (fun U : Configuration (nuclearSubset m ν A) => U.val l) hCore
    change W.val (nuclearSubsetEmbedding m ν A l) = Y.val (nuclearSubsetEmbedding m ν A l) at hCoord
    rw [hl] at hCoord
    exact hCoord
  exact hSpectator ⟨j, hj⟩

/-- The original shapes and centres on a subset determine all of its
nuclear coordinates. -/
theorem nuclearSubsetConfiguration_eq_of_fixedShape_centres
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {Y W : Configuration m} {c d : ι → Spatial}
    (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (hW : (W, d) ∈ fixedShapeCentreLayouts m ν Q) (hEq : ∀ j ∈ A, c j = d j) :
    nuclearSubsetConfiguration m Y ν A = nuclearSubsetConfiguration m W ν A := by
  apply Subtype.ext
  funext j
  let i := nuclearSubsetEmbedding m ν A j
  have hi : i ∈ range (nuclearSubsetEmbedding m ν A) := ⟨j, rfl⟩
  rw [nuclearSubsetEmbedding_range] at hi
  let a := ν i
  have hEq' : nuclearFragmentConfiguration m Y ν a = nuclearFragmentConfiguration m W ν a := by
    rw [show nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a) from hY a,
      show nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (d a) (Q a) from hW a,
      hEq a hi]
  have hki : i ∈ range (nuclearFragmentEmbedding m ν a) := by
    rw [nuclearFragmentEmbedding_range]
    rfl
  obtain ⟨k, hk⟩ := hki
  have hCoord := congrArg (fun U : Configuration (nuclearFragment m ν a) => U.val k) hEq'
  change Y.val (nuclearFragmentEmbedding m ν a k) = W.val (nuclearFragmentEmbedding m ν a k) at hCoord
  rwa [hk] at hCoord

end Isomerization
