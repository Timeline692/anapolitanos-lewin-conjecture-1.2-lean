import Isomerization.MultiClusterSubsetSpectatorPathLift
import Isomerization.MultiClusterPhysicalShellEntry

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nuclear labels inside a selected subsystem, with their original
fragment names retained. -/
def nuclearSubsetOriginalLabel (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (j : Fin (nuclearSubset m ν A).nuclei) : A :=
  ⟨ν (nuclearSubsetEmbedding m ν A j), nuclearSubsetEmbedding_mem m ν A j⟩

omit [Fintype ι] in
theorem nuclearSubsetOriginalLabel_surjective (m : Molecule) (ν : Fin m.nuclei → ι)
    (hν : Function.Surjective ν) (A : Finset ι) : Function.Surjective (nuclearSubsetOriginalLabel m ν A) := by
  intro a
  obtain ⟨j, hj⟩ := hν a.val
  have hRange : j ∈ range (nuclearSubsetEmbedding m ν A) := by
    rw [nuclearSubsetEmbedding_range]
    change ν j ∈ A
    rw [hj]
    exact a.property
  obtain ⟨l, hl⟩ := hRange
  exact ⟨l, Subtype.ext ((congrArg ν hl).trans hj)⟩

omit [Fintype ι] in
theorem exists_nuclearSubsetOriginalFragment_reindex (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (a : A) :
    let M := nuclearSubset m ν A
    let σ := nuclearSubsetOriginalLabel m ν A
    ∃ e : Fin (nuclearFragment M σ a).nuclei ≃ Fin (nuclearFragment m ν a.val).nuclei,
      ∀ l, nuclearSubsetEmbedding m ν A (nuclearFragmentEmbedding M σ a l) =
        nuclearFragmentEmbedding m ν a.val (e l) := by
  intro M σ
  let f := nuclearSubsetEmbedding m ν A ∘ nuclearFragmentEmbedding M σ a
  have hRange : range f = range (nuclearFragmentEmbedding m ν a.val) := by
    rw [nuclearFragmentEmbedding_range]
    ext j
    constructor
    · rintro ⟨l, rfl⟩
      exact congrArg (fun b : A => b.val) (nuclearFragmentEmbedding_label M σ a l)
    · intro hj
      change ν j = a.val at hj
      have hSome : j ∈ range (nuclearSubsetEmbedding m ν A) := by
        rw [nuclearSubsetEmbedding_range]
        change ν j ∈ A
        rw [hj]
        exact a.property
      obtain ⟨i, hi⟩ := hSome
      have hInside : i ∈ range (nuclearFragmentEmbedding M σ a) := by
        rw [nuclearFragmentEmbedding_range]
        exact Subtype.ext ((congrArg ν hi).trans hj)
      obtain ⟨l, hl⟩ := hInside
      exact ⟨l, (congrArg (nuclearSubsetEmbedding m ν A) hl).trans hi⟩
  obtain ⟨e, he⟩ := exists_nuclearReindex_of_range_eq f (nuclearFragmentEmbedding m ν a.val)
    ((nuclearSubsetEmbedding m ν A).injective.comp (nuclearFragmentEmbedding M σ a).injective)
    (nuclearFragmentEmbedding m ν a.val).injective hRange
  exact ⟨e, fun l => (he l).symm⟩

/-- Decompose a sum over the chosen original labels and their complement. -/
theorem sum_nuclearSubsetOriginal_and_spectator {G : Type*} [AddCommMonoid G]
    (A : Finset ι) (f : ι → G) :
    (∑ a : A, f a.val) + (∑ a : NuclearSubsetSpectator A, f a.val) = ∑ a, f a := by
  rw [← Finset.sum_subtype A (fun _ => Iff.rfl) f,
    ← Finset.sum_subtype (Finset.univ \ A) (fun j => by simp) f, add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ A)

/-- Reindex the original internal shapes inside the selected subsystem. -/
def nuclearSubsetOriginalShapes (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (e : ∀ a : A, Fin (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a).nuclei ≃
      Fin (nuclearFragment m ν a.val).nuclei) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (a : A) : Configuration (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a) :=
  ⟨(Q a.val).val ∘ e a, (Q a.val).property.comp (e a).injective⟩

omit [Fintype ι] in
theorem nuclearSubsetOriginalShapes_layout (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (e : ∀ a : A, Fin (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a).nuclei ≃
      Fin (nuclearFragment m ν a.val).nuclei)
    (he : ∀ (a : A) l, nuclearSubsetEmbedding m ν A
      (nuclearFragmentEmbedding (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a l) =
      nuclearFragmentEmbedding m ν a.val (e a l))
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (Y : Configuration m) (c : ι → Spatial)
    (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q) :
    (nuclearSubsetConfiguration m Y ν A, fun a : A => c a.val) ∈
      fixedShapeCentreLayouts (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A)
        (nuclearSubsetOriginalShapes m ν A e Q) := by
  intro a
  apply Subtype.ext
  funext l
  change Y.val (nuclearSubsetEmbedding m ν A (nuclearFragmentEmbedding _ _ a l)) =
    (Q a.val).val (e a l) + c a.val
  rw [he a l]
  exact congrArg (fun Z : Configuration (nuclearFragment m ν a.val) => Z.val (e a l)) (hY a.val)

omit [Fintype ι] in
/-- The restricted fixed-shape layout and the individually placed exterior
fragments recover the original fixed-shape layout. -/
theorem fixedShapeCentreLayouts_of_nuclearSubsetOriginalShapes_layout
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (e : ∀ a : A, Fin (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a).nuclei ≃
      Fin (nuclearFragment m ν a.val).nuclei)
    (he : ∀ (a : A) l, nuclearSubsetEmbedding m ν A
      (nuclearFragmentEmbedding (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a l) =
      nuclearFragmentEmbedding m ν a.val (e a l))
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (Y : Configuration m) (c : ι → Spatial)
    (hInside : (nuclearSubsetConfiguration m Y ν A, fun a : A => c a.val) ∈
      fixedShapeCentreLayouts (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A)
        (nuclearSubsetOriginalShapes m ν A e Q))
    (hOutside : ∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y ν a.val =
      translate (nuclearFragment m ν a.val) (c a.val) (Q a.val)) :
    (Y, c) ∈ fixedShapeCentreLayouts m ν Q := by
  intro a
  by_cases ha : a ∈ A
  · let b : A := ⟨a, ha⟩
    apply Subtype.ext
    funext k
    obtain ⟨l, rfl⟩ := (e b).surjective k
    have h := congrArg (fun X : Configuration
      (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) b) => X.val l) (hInside b)
    change Y.val (nuclearSubsetEmbedding m ν A (nuclearFragmentEmbedding _ _ b l)) =
      (Q a).val (e b l) + c a at h
    rw [he b l] at h
    exact h
  · exact hOutside ⟨a, ha⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- A neutral optimal allocation stays optimal on every selected subsystem.
The subsystem electron count and threshold add to the original full count
and threshold after adding the isolated complement. -/
theorem exists_nuclearSubsetOriginal_neutral_optimal (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (hA : A.Nonempty) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν A
    let σ := nuclearSubsetOriginalLabel m ν A
    ∃ e : ∀ a : A, Fin (nuclearFragment M σ a).nuclei ≃ Fin (nuclearFragment m ν a.val).nuclei,
      (∀ a l, nuclearSubsetEmbedding m ν A (nuclearFragmentEmbedding M σ a l) =
        nuclearFragmentEmbedding m ν a.val (e a l)) ∧
      let P := nuclearSubsetOriginalShapes m ν A e Q
      let D := fragmentThreshold (nuclearFragment M σ) P M.electrons
      (∑ a : A, fragmentGroundEnergy (nuclearFragment M σ a) (P a) (nuclearFragment M σ a).electrons) = D ∧
      M.electrons + (∑ j : NuclearSubsetSpectator A, (nuclearFragment m ν j.val).electrons) = m.electrons ∧
      D + (∑ j : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν j.val) (Q j.val)
        (nuclearFragment m ν j.val).electrons) = fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  intro M σ
  letI : Nonempty A := hA.to_subtype
  choose e he using fun a : A => exists_nuclearSubsetOriginalFragment_reindex m ν A a
  refine ⟨e, he, ?_⟩
  let P := nuclearSubsetOriginalShapes m ν A e Q
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a)
  let G (a : A) := fragmentGroundEnergy (nuclearFragment M σ a) (P a)
  let n (a : ι) := (nuclearFragment m ν a).electrons
  let D := fragmentThreshold (nuclearFragment M σ) P M.electrons
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  have hN (a : A) : (nuclearFragment M σ a).electrons = n a.val :=
    (electrons_reindex_nuclei _ _ (e a) (fun l => congrArg m.charge (he a l).symm)).symm
  have hG (a : A) (k : ℕ) : G a k = F a.val k :=
    (fragmentGroundEnergy_reindex_nuclei _ _ (P a) (Q a.val) (e a)
      (fun l => congrArg m.charge (he a l).symm) (fun _ => rfl) k).symm
  have hSubCount : (∑ a : A, n a.val) = M.electrons := by
    simpa only [hN] using sum_nuclearFragment_electrons M σ
  have hCount : M.electrons + (∑ a : NuclearSubsetSpectator A, n a.val) = m.electrons := by
    rw [← hSubCount, sum_nuclearSubsetOriginal_and_spectator]
    exact sum_nuclearFragment_electrons m ν
  have hD : (∑ a : A, F a.val (n a.val)) = D := by
    change (∑ a : A, F a.val (n a.val)) = dissociationThreshold G M.electrons
    apply le_antisymm
    · obtain ⟨p, hp⟩ := dissociationThreshold_attained G M.electrons
      let f (a : ι) : ℕ := if h : a ∈ A then p.val ⟨a, h⟩ else n a
      have hOwned (a : A) : f a.val = p.val a := dif_pos a.property
      have hOther (a : NuclearSubsetSpectator A) : f a.val = n a.val := dif_neg a.property
      have hf : ∑ a, f a = m.electrons := by
        rw [← sum_nuclearSubsetOriginal_and_spectator A f]
        simp only [hOwned, hOther, p.property]
        exact hCount
      have hFull : E ≤ ∑ a, F a (f a) := dissociationThreshold_le_allocation F m.electrons ⟨f, hf⟩
      rw [← sum_nuclearSubsetOriginal_and_spectator A (fun a => F a (f a))] at hFull
      simp only [hOwned, hOther, ← hG, hp] at hFull
      have hDecomp : (∑ a : A, F a.val (n a.val)) + (∑ a : NuclearSubsetSpectator A, F a.val (n a.val)) = E :=
        (sum_nuclearSubsetOriginal_and_spectator A (fun a => F a (n a))).trans hOpt
      linarith only [hFull, hDecomp]
    · have h := dissociationThreshold_le_allocation G M.electrons ⟨fun a => n a.val, hSubCount⟩
      simpa only [hG] using h
  refine ⟨?_, hCount, ?_⟩
  · change (∑ a : A, G a (nuclearFragment M σ a).electrons) = D
    simpa only [hN, hG] using hD
  · change D + (∑ j : NuclearSubsetSpectator A, F j.val (n j.val)) = E
    rw [← hD]
    exact (sum_nuclearSubsetOriginal_and_spectator A (fun a => F a (n a))).trans hOpt

end Isomerization
