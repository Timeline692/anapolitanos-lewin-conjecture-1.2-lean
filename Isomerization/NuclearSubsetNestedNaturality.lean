import Isomerization.NuclearSubsetNeutralOptimal

open Set

noncomputable section
namespace Isomerization

/-- Restricting the original configuration in two stages enumerates exactly
the same original nuclei as restricting once to the image labels. -/
theorem exists_nuclearSubsetNested_reindex
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (B : Finset A) (I : Finset ι) (hI : B.image Subtype.val = I) :
    let M := nuclearSubset m ν A
    let σ := nuclearSubsetOriginalLabel m ν A
    let N := nuclearSubset M σ B
    ∃ e : Fin N.nuclei ≃ Fin (nuclearSubset m ν I).nuclei, ∀ l,
      nuclearSubsetEmbedding m ν I (e l) = nuclearSubsetEmbedding m ν A (nuclearSubsetEmbedding M σ B l) := by
  intro M σ N
  let f := nuclearSubsetEmbedding m ν A ∘ nuclearSubsetEmbedding M σ B
  apply exists_nuclearReindex_of_range_eq f (nuclearSubsetEmbedding m ν I)
    ((nuclearSubsetEmbedding m ν A).injective.comp (nuclearSubsetEmbedding M σ B).injective)
    (nuclearSubsetEmbedding m ν I).injective
  rw [nuclearSubsetEmbedding_range, ← hI]
  ext j
  constructor
  · rintro ⟨l, rfl⟩
    change ν (f l) ∈ B.image Subtype.val
    exact Finset.mem_image.mpr ⟨σ (nuclearSubsetEmbedding M σ B l), nuclearSubsetEmbedding_mem M σ B l, rfl⟩
  · intro hj
    change ν j ∈ B.image Subtype.val at hj
    obtain ⟨a, ha, hν⟩ := Finset.mem_image.mp hj
    have hRange : j ∈ range (nuclearSubsetEmbedding m ν A) := by
      rw [nuclearSubsetEmbedding_range]
      change ν j ∈ A
      rw [← hν]
      exact a.property
    obtain ⟨t, ht⟩ := hRange
    have hLabel : σ t = a := Subtype.ext ((congrArg ν ht).trans hν.symm)
    have hRange' : t ∈ range (nuclearSubsetEmbedding M σ B) := by
      rw [nuclearSubsetEmbedding_range]
      change σ t ∈ B
      rwa [hLabel]
    obtain ⟨l, hl⟩ := hRange'
    exact ⟨l, (congrArg (nuclearSubsetEmbedding m ν A) hl).trans ht⟩

/-- Nested nuclear restriction preserves each charge and coordinate under
one exact reindexing, and hence preserves neutral ground energy. -/
theorem exists_nuclearSubsetNested_reindex_energy
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (B : Finset A) (I : Finset ι) (hI : B.image Subtype.val = I) :
    let M := nuclearSubset m ν A
    let σ := nuclearSubsetOriginalLabel m ν A
    let N := nuclearSubset M σ B
    let R := nuclearSubset m ν I
    ∃ e : Fin N.nuclei ≃ Fin R.nuclei,
      (∀ l, R.charge (e l) = N.charge l) ∧
      (∀ (Y : Configuration m) l, (nuclearSubsetConfiguration m Y ν I).val (e l) =
        (nuclearSubsetConfiguration M (nuclearSubsetConfiguration m Y ν A) σ B).val l) ∧
      ∀ Y : Configuration m,
        groundEnergy N (nuclearSubsetConfiguration M (nuclearSubsetConfiguration m Y ν A) σ B) =
          groundEnergy R (nuclearSubsetConfiguration m Y ν I) := by
  intro M σ N R
  obtain ⟨e, he⟩ := exists_nuclearSubsetNested_reindex m ν A B I hI
  have hCharge (l : Fin N.nuclei) : R.charge (e l) = N.charge l := congrArg m.charge (he l)
  have hGeometry (Y : Configuration m) (l : Fin N.nuclei) : (nuclearSubsetConfiguration m Y ν I).val (e l) =
      (nuclearSubsetConfiguration M (nuclearSubsetConfiguration m Y ν A) σ B).val l := congrArg Y.val (he l)
  refine ⟨e, hCharge, hGeometry, fun Y => ?_⟩
  let P := nuclearSubsetConfiguration M (nuclearSubsetConfiguration m Y ν A) σ B
  let W := nuclearSubsetConfiguration m Y ν I
  change groundEnergy N P = groundEnergy R W
  rw [← fragmentGroundEnergy_neutral N P, ← fragmentGroundEnergy_neutral R W,
    electrons_reindex_nuclei N R e hCharge]
  exact (fragmentGroundEnergy_reindex_nuclei N R P W e hCharge (hGeometry Y) N.electrons).symm

/-- Equality of the nested nuclear projection is exactly equality of the
original projection to the same labels. -/
theorem nuclearSubsetNested_configuration_eq_iff
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) (B : Finset A) (I : Finset ι) (hI : B.image Subtype.val = I)
    (Y W : Configuration m) :
    let M := nuclearSubset m ν A
    let σ := nuclearSubsetOriginalLabel m ν A
    nuclearSubsetConfiguration M (nuclearSubsetConfiguration m Y ν A) σ B =
        nuclearSubsetConfiguration M (nuclearSubsetConfiguration m W ν A) σ B ↔
      nuclearSubsetConfiguration m Y ν I = nuclearSubsetConfiguration m W ν I := by
  intro M σ
  obtain ⟨e, _, hGeometry, _⟩ := exists_nuclearSubsetNested_reindex_energy m ν A B I hI
  constructor
  · intro h
    apply Subtype.ext
    funext j
    obtain ⟨l, rfl⟩ := e.surjective j
    rw [hGeometry Y, hGeometry W, h]
  · intro h
    apply Subtype.ext
    funext l
    rw [← hGeometry Y l, ← hGeometry W l, h]

end Isomerization
