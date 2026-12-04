import Isomerization.NuclearSubset
import Isomerization.Translation

open Function Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- The Boolean labels of the two physical fragments in the induced pair. -/
def closePairFragmentLabel (i j : ι) : Bool → ι
  | false => i
  | true => j

/-- Each branch of the pair's nested nuclear split has the same labelled
nuclei as the corresponding fragment of the original molecule. -/
theorem exists_nuclearSubsetPair_reindex (m : Molecule) (ν : Fin m.nuclei → ι)
    {i j : ι} (hij : i ≠ j) :
    let M := nuclearSubset m ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    ∃ e : ∀ b : Bool, Fin (nuclearFragment M σ b).nuclei ≃
        Fin (nuclearFragment m ν (closePairFragmentLabel i j b)).nuclei,
      ∀ b k, nuclearFragmentEmbedding m ν (closePairFragmentLabel i j b) (e b k) =
        nuclearSubsetInsertEmbedding m ν i {j} b k := by
  intro M σ
  obtain ⟨e₀, h₀⟩ := exists_nuclearSubsetInsert_left_reindex m ν i ({j} : Finset ι)
  have hNotMem : i ∉ ({j} : Finset ι) := by simpa only [Finset.mem_singleton] using hij
  obtain ⟨e₁, h₁⟩ := exists_nuclearSubsetInsert_right_reindex m ν i ({j} : Finset ι) hNotMem
  obtain ⟨e₂, h₂⟩ := exists_nuclearReindex_of_range_eq (nuclearSubsetEmbedding m ν ({j} : Finset ι))
    (nuclearFragmentEmbedding m ν j) (nuclearSubsetEmbedding m ν ({j} : Finset ι)).injective
    (nuclearFragmentEmbedding m ν j).injective (by
      rw [nuclearSubsetEmbedding_range, nuclearFragmentEmbedding_range]
      ext k
      simp only [mem_setOf_eq, Finset.mem_singleton])
  let e (b : Bool) : Fin (nuclearFragment M σ b).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel i j b)).nuclei := by
    cases b
    · exact e₀
    · exact e₁.trans e₂
  refine ⟨e, fun b k => ?_⟩
  cases b
  · exact h₀ k
  · exact (h₂ (e₁ k)).trans (h₁ k)

/-- The neutral electron number of the induced pair is the sum of the
neutral electron numbers of its two original fragments. -/
theorem nuclearSubsetPair_electrons_eq (m : Molecule) (ν : Fin m.nuclei → ι)
    {i j : ι} (hij : i ≠ j) :
    (nuclearSubset m ν {i, j}).electrons =
      (nuclearFragment m ν i).electrons + (nuclearFragment m ν j).electrons := by
  let M := nuclearSubset m ν {i, j}
  let σ := nuclearSubsetInsertLabel m ν i {j}
  obtain ⟨e, he⟩ := exists_nuclearSubsetPair_reindex m ν hij
  have hCharge (b : Bool) : (nuclearFragment M σ b).electrons =
      (nuclearFragment m ν (closePairFragmentLabel i j b)).electrons :=
    (electrons_reindex_nuclei _ _ (e b) (fun k => congrArg m.charge (he b k))).symm
  calc
    _ = ∑ b : Bool, (nuclearFragment M σ b).electrons := (sum_nuclearFragment_electrons M σ).symm
    _ = _ := by
      simp only [Fintype.sum_bool, hCharge, closePairFragmentLabel]
      exact Nat.add_comm _ _

/-- The induced internal shapes reindex each original fragment in the
actual order of nuclei inherited by the two-fragment molecule. -/
def closePairShapeRestriction (m : Molecule) (ν : Fin m.nuclei → ι) (i j : ι)
    (e : ∀ b : Bool, Fin (nuclearFragment (nuclearSubset m ν {i, j})
        (nuclearSubsetInsertLabel m ν i {j}) b).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel i j b)).nuclei)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (b : Bool) :
    Configuration (nuclearFragment (nuclearSubset m ν {i, j}) (nuclearSubsetInsertLabel m ν i {j}) b) :=
  ⟨(Q (closePairFragmentLabel i j b)).val ∘ e b,
    (Q (closePairFragmentLabel i j b)).property.comp (e b).injective⟩

theorem continuous_closePairShapeRestriction (m : Molecule) (ν : Fin m.nuclei → ι) (i j : ι)
    (e : ∀ b : Bool, Fin (nuclearFragment (nuclearSubset m ν {i, j})
        (nuclearSubsetInsertLabel m ν i {j}) b).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel i j b)).nuclei) :
    Continuous (closePairShapeRestriction m ν i j e) := by
  apply continuous_pi
  intro b
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact (continuous_apply (e b k)).comp
    (continuous_subtype_val.comp (continuous_apply (closePairFragmentLabel i j b)))

/-- Restricting the full layout to its pair commutes exactly with
translating the reindexed internal shapes to the two original centres. -/
theorem closePairShapeRestriction_layout (m : Molecule) (ν : Fin m.nuclei → ι) (i j : ι)
    (e : ∀ b : Bool, Fin (nuclearFragment (nuclearSubset m ν {i, j})
        (nuclearSubsetInsertLabel m ν i {j}) b).nuclei ≃
      Fin (nuclearFragment m ν (closePairFragmentLabel i j b)).nuclei)
    (he : ∀ b k, nuclearFragmentEmbedding m ν (closePairFragmentLabel i j b) (e b k) =
        nuclearSubsetInsertEmbedding m ν i {j} b k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (Y : Configuration m) (c : ι → Spatial)
    (hShape : ∀ a, nuclearFragmentConfiguration m Y ν a =
      translate (nuclearFragment m ν a) (c a) (Q a)) (b : Bool) :
    let M := nuclearSubset m ν {i, j}
    let W := nuclearSubsetConfiguration m Y ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    nuclearFragmentConfiguration M W σ b =
      translate (nuclearFragment M σ b) (c (closePairFragmentLabel i j b))
        (closePairShapeRestriction m ν i j e Q b) := by
  apply Subtype.ext
  funext k
  let a := closePairFragmentLabel i j b
  have h := congrArg (fun Z : Configuration (nuclearFragment m ν a) => Z.val (e b k)) (hShape a)
  change Y.val (nuclearFragmentEmbedding m ν a (e b k)) =
    (Q a).val (e b k) + c a at h
  change Y.val (nuclearSubsetInsertEmbedding m ν i {j} b k) = (Q a).val (e b k) + c a
  exact (congrArg Y.val (he b k)).symm.trans h

/-- The induced pair's internal shapes have a compact nonempty family
given by the exact image of the original family under continuous restriction. -/
theorem exists_closePair_compact_shapes (m : Molecule) (ν : Fin m.nuclei → ι)
    {i j : ι} (hij : i ≠ j) {K : Set (∀ a, Configuration (nuclearFragment m ν a))}
    (hK : IsCompact K) (hne : K.Nonempty) :
    let M := nuclearSubset m ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    ∃ restrict : (∀ a, Configuration (nuclearFragment m ν a)) →
        (∀ b, Configuration (nuclearFragment M σ b)),
      Continuous restrict ∧ IsCompact (restrict '' K) ∧ (restrict '' K).Nonempty ∧
      ∀ (Q : ∀ a, Configuration (nuclearFragment m ν a)) (Y : Configuration m) (c : ι → Spatial),
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
        ∀ b, nuclearFragmentConfiguration M (nuclearSubsetConfiguration m Y ν {i, j}) σ b =
          translate (nuclearFragment M σ b) (c (closePairFragmentLabel i j b)) (restrict Q b) := by
  intro M σ
  obtain ⟨e, he⟩ := exists_nuclearSubsetPair_reindex m ν hij
  let restrict := closePairShapeRestriction m ν i j e
  have hCont : Continuous restrict := continuous_closePairShapeRestriction m ν i j e
  exact ⟨restrict, hCont, hK.image hCont, hne.image restrict,
    closePairShapeRestriction_layout m ν i j e he⟩

end Isomerization
