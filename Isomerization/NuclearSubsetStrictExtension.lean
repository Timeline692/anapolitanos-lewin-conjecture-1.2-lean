import Isomerization.NuclearSubsetNeutralOptimal

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 6500000 in
/-- Realize a fixed-shape, strictly bound selected subsystem as the exact
restriction of the full molecule, with prescribed remote spectator sites. -/
theorem exists_nuclearSubsetOriginal_strict_fixedShape_extension
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (e : ∀ a : A, Fin (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a).nuclei ≃
      Fin (nuclearFragment m ν a.val).nuclei)
    (he : ∀ (a : A) l, nuclearSubsetEmbedding m ν A
      (nuclearFragmentEmbedding (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a l) =
      nuclearFragmentEmbedding m ν a.val (e a l))
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (P : Configuration (nuclearSubset m ν A)) (c : A → Spatial)
    (hP : (P, c) ∈ fixedShapeCentreLayouts (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A)
      (nuclearSubsetOriginalShapes m ν A e Q))
    (hCount : (nuclearSubset m ν A).electrons +
      (∑ a : NuclearSubsetSpectator A, (nuclearFragment m ν a.val).electrons) = m.electrons)
    (D : ℝ) (hBelow : groundEnergy (nuclearSubset m ν A) P < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ site : NuclearSubsetSpectator A → Spatial,
      (∀ a, L ≤ ‖site a‖) → (Pairwise fun a b => L ≤ dist (site a) (site b)) →
      ∃ Y : Configuration m,
        let d (a : ι) : Spatial := if h : a ∈ A then c ⟨a, h⟩ else site ⟨a, h⟩
        (Y, d) ∈ fixedShapeCentreLayouts m ν Q ∧ nuclearSubsetConfiguration m Y ν A = P ∧
        groundEnergy m Y < D + ∑ a : NuclearSubsetSpectator A,
          fragmentGroundEnergy (nuclearFragment m ν a.val) (Q a.val) (nuclearFragment m ν a.val).electrons := by
  let M := nuclearSubset m ν A
  let n (a : NuclearSubsetSpectator A) := (nuclearFragment m ν a.val).electrons
  have hEnergy : fragmentGroundEnergy M P M.electrons < D := by
    rwa [fragmentGroundEnergy_neutral]
  obtain ⟨L, hL, hExtend⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A (fun _ : Unit => P) continuous_const (fun a => Q a.val) M.electrons n hCount D (fun _ => hEnergy)
  refine ⟨L, hL, fun site hFar hSep => ?_⟩
  obtain ⟨F, _, hMerge, hSpectator, hFull⟩ := hExtend site hFar hSep
  let d (a : ι) : Spatial := if h : a ∈ A then c ⟨a, h⟩ else site ⟨a, h⟩
  have hInside : (nuclearSubsetConfiguration m (F ()) ν A, fun a : A => d a.val) ∈
      fixedShapeCentreLayouts M (nuclearSubsetOriginalLabel m ν A) (nuclearSubsetOriginalShapes m ν A e Q) := by
    have hd : (fun a : A => d a.val) = c := funext fun a => dif_pos a.property
    rw [hMerge (), hd]
    exact hP
  have hOutside (a : NuclearSubsetSpectator A) : nuclearFragmentConfiguration m (F ()) ν a.val =
      translate (nuclearFragment m ν a.val) (d a.val) (Q a.val) := by
    rw [show d a.val = site a from dif_neg a.property]
    exact hSpectator () a
  exact ⟨F (), fixedShapeCentreLayouts_of_nuclearSubsetOriginalShapes_layout m ν A e he Q (F ()) d
    hInside hOutside, hMerge (), hFull ()⟩

end Isomerization
