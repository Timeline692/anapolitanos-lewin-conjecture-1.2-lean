import Isomerization.ClosePairCompactShapes
import Isomerization.OccupationGroundEnergySelection

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_separate_two {G : Type*} [AddCommMonoid G]
    (f : ι → G) {i j : ι} (hij : i ≠ j) :
    (∑ a, f a) = (∑ a ∈ (Finset.univ.erase i).erase j, f a) + f j + f i := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ i)]

/-- Replacing just the two occupations by an allocation with the same
pair count extends to the full isolated sum with exactly the pair change. -/
theorem exists_electronAllocation_replace_two {n : ℕ} (q : ElectronAllocation ι n)
    {i j : ι} (hij : i ≠ j) {x y : ℕ} (hCount : x + y = q.val i + q.val j) :
    ∃ p : ElectronAllocation ι n, p.val i = x ∧ p.val j = y ∧
      ∀ (f : ι → ℕ → ℝ),
        (∑ a, f a (p.val a)) + f i (q.val i) + f j (q.val j) =
          (∑ a, f a (q.val a)) + f i x + f j y := by
  let g (a : ι) := if a = i then x else if a = j then y else q.val a
  have hi : g i = x := by simp [g]
  have hj : g j = y := by simp [g, hij.symm]
  have hOther (a : ι) (ha : a ∈ (Finset.univ.erase i).erase j) : g a = q.val a := by
    simp only [g, if_neg (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)),
      if_neg (Finset.ne_of_mem_erase ha)]
  have hSum : (∑ a, g a) = n := by
    calc
      _ = (∑ a ∈ (Finset.univ.erase i).erase j, g a) + g j + g i := sum_separate_two g hij
      _ = (∑ a ∈ (Finset.univ.erase i).erase j, q.val a) + q.val j + q.val i := by
        have hRest : (∑ a ∈ (Finset.univ.erase i).erase j, g a) =
            ∑ a ∈ (Finset.univ.erase i).erase j, q.val a := Finset.sum_congr rfl hOther
        have hCounts : y + x = q.val j + q.val i := by
          rw [add_comm y x, hCount, add_comm (q.val i)]
        simp only [hRest, hi, hj, add_assoc, hCounts]
      _ = n := (sum_separate_two q.val hij).symm.trans q.property
  refine ⟨⟨g, hSum⟩, hi, hj, fun f => ?_⟩
  have hRest : (∑ a ∈ (Finset.univ.erase i).erase j, f a (g a)) =
      ∑ a ∈ (Finset.univ.erase i).erase j, f a (q.val a) :=
    Finset.sum_congr rfl fun a ha => congrArg (f a) (hOther a ha)
  change (∑ a, f a (g a)) + f i (q.val i) + f j (q.val j) =
    (∑ a, f a (q.val a)) + f i x + f j y
  rw [sum_separate_two (fun a => f a (g a)) hij, sum_separate_two (fun a => f a (q.val a)) hij,
    hRest, hi, hj]
  ring

/-- Neutral optimality for the full dissociation allocation implies
neutral optimality for the actual isolated pair. Ties are permitted. -/
theorem fragmentThreshold_closePair_eq_neutral_of_full_neutral_optimal
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {i j : ι} (hij : i ≠ j)
    (hOpt : ∀ q : ElectronAllocation ι m.electrons,
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
        (nuclearFragment m ν a).electrons) ≤
      ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (q.val a)) :
    let M := nuclearSubset m ν {i, j}
    let W := nuclearSubsetConfiguration m Y ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    fragmentThreshold (nuclearFragment M σ) (nuclearFragmentConfiguration M W σ) M.electrons =
      fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y ν i)
          (nuclearFragment m ν i).electrons +
        fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j)
          (nuclearFragment m ν j).electrons := by
  intro M W σ
  let Z (a : ι) := (nuclearFragment m ν a).electrons
  let f (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
  let F (b : Bool) := fragmentGroundEnergy (nuclearFragment M σ b) (nuclearFragmentConfiguration M W σ b)
  let q : ElectronAllocation ι m.electrons := ⟨Z, sum_nuclearFragment_electrons m ν⟩
  obtain ⟨e, he⟩ := exists_nuclearSubsetPair_reindex m ν hij
  have hEnergy (b : Bool) (n : ℕ) : F b n = f (closePairFragmentLabel i j b) n := by
    let a := closePairFragmentLabel i j b
    exact (fragmentGroundEnergy_reindex_nuclei (nuclearFragment M σ b) (nuclearFragment m ν a)
      (nuclearFragmentConfiguration M W σ b) (nuclearFragmentConfiguration m Y ν a) (e b)
      (fun l => congrArg m.charge (he b l)) (fun l => congrArg Y.val (he b l)) n).symm
  have hSum (p : ElectronAllocation Bool M.electrons) :
      (∑ b, F b (p.val b)) = f i (p.val false) + f j (p.val true) := by
    simp only [Fintype.sum_bool, hEnergy, closePairFragmentLabel]
    exact add_comm _ _
  have hM : M.electrons = Z i + Z j := nuclearSubsetPair_electrons_eq m ν hij
  change dissociationThreshold F M.electrons = f i (Z i) + f j (Z j)
  let p₀ : ElectronAllocation Bool M.electrons :=
    ⟨(fun b => Z (closePairFragmentLabel i j b)), by
      rw [Fintype.sum_bool, hM]
      exact Nat.add_comm _ _⟩
  apply le_antisymm
  · have hp₀ := dissociationThreshold_le_allocation F M.electrons p₀
    rw [hSum] at hp₀
    exact hp₀
  · obtain ⟨p, hp⟩ := dissociationThreshold_attained F M.electrons
    have hpCount : p.val false + p.val true = Z i + Z j := by
      rw [add_comm, ← Fintype.sum_bool, p.property, hM]
    obtain ⟨Q, _, _, hQ⟩ := exists_electronAllocation_replace_two q hij hpCount
    have h := hOpt Q
    change (∑ a, f a (q.val a)) ≤ ∑ a, f a (Q.val a) at h
    have hCompare := hQ f
    change (∑ a, f a (Q.val a)) + f i (Z i) + f j (Z j) =
      (∑ a, f a (q.val a)) + f i (p.val false) + f j (p.val true) at hCompare
    rw [← hp, hSum]
    linarith only [h, hCompare]

end Isomerization
