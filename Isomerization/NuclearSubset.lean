import Isomerization.NuclearReindex

noncomputable section

namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

private def nuclearSubsetLabel (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (i : Fin m.nuclei) : Bool :=
  decide (ν i ∈ A)

/-- Restrict the molecule to the nuclei labelled by a member of `A`. -/
def nuclearSubset (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι) : Molecule :=
  nuclearFragment m (nuclearSubsetLabel m ν A) true

def nuclearSubsetConfiguration (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (A : Finset ι) : Configuration (nuclearSubset m ν A) :=
  nuclearFragmentConfiguration m Y (nuclearSubsetLabel m ν A) true

def nuclearSubsetEmbedding (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι) :
    Fin (nuclearSubset m ν A).nuclei ↪o Fin m.nuclei :=
  nuclearFragmentEmbedding m (nuclearSubsetLabel m ν A) true

@[simp]
theorem nuclearSubset_charge (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (i : Fin (nuclearSubset m ν A).nuclei) :
    (nuclearSubset m ν A).charge i = m.charge (nuclearSubsetEmbedding m ν A i) := rfl

@[simp]
theorem nuclearSubsetConfiguration_apply (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (A : Finset ι) (i : Fin (nuclearSubset m ν A).nuclei) :
    (nuclearSubsetConfiguration m Y ν A).val i = Y.val (nuclearSubsetEmbedding m ν A i) := rfl

theorem nuclearSubsetEmbedding_range (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι) :
    Set.range (nuclearSubsetEmbedding m ν A) = {i | ν i ∈ A} := by
  calc
    _ = {i | nuclearSubsetLabel m ν A i = true} :=
      nuclearFragmentEmbedding_range m (nuclearSubsetLabel m ν A) true
    _ = _ := by ext i; simp [nuclearSubsetLabel]

theorem nuclearSubsetEmbedding_mem (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (i : Fin (nuclearSubset m ν A).nuclei) : ν (nuclearSubsetEmbedding m ν A i) ∈ A := by
  have hi : nuclearSubsetEmbedding m ν A i ∈ Set.range (nuclearSubsetEmbedding m ν A) :=
    ⟨i, rfl⟩
  rw [nuclearSubsetEmbedding_range] at hi
  exact hi

@[simp]
theorem nuclearSubset_empty_nuclei (m : Molecule) (ν : Fin m.nuclei → ι) :
    (nuclearSubset m ν ∅).nuclei = 0 := by
  change (nuclearFragmentIndices m (nuclearSubsetLabel m ν ∅) true).card = 0
  apply Finset.card_eq_zero.mpr
  ext i
  simp [nuclearSubsetLabel]

theorem exists_nuclearSubset_univ_reindex [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι) :
    ∃ e : Fin (nuclearSubset m ν Finset.univ).nuclei ≃ Fin m.nuclei,
      ∀ i, e i = nuclearSubsetEmbedding m ν Finset.univ i := by
  apply exists_nuclearReindex_of_range_eq (nuclearSubsetEmbedding m ν Finset.univ)
    id (nuclearSubsetEmbedding m ν Finset.univ).injective Function.injective_id
  rw [nuclearSubsetEmbedding_range, Set.range_id]
  ext i
  simp

/-- Inside the enlarged subset, false denotes the new fragment and true
denotes the previously selected fragments. -/
def nuclearSubsetInsertLabel (m : Molecule) (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) :
    Fin (nuclearSubset m ν (insert a A)).nuclei → Bool :=
  fun i => decide (ν (nuclearSubsetEmbedding m ν (insert a A) i) ≠ a)

@[simp]
theorem nuclearSubsetInsertLabel_eq_false (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (i : Fin (nuclearSubset m ν (insert a A)).nuclei) :
    nuclearSubsetInsertLabel m ν a A i = false ↔
      ν (nuclearSubsetEmbedding m ν (insert a A) i) = a := by
  simp [nuclearSubsetInsertLabel]

@[simp]
theorem nuclearSubsetInsertLabel_eq_true (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (i : Fin (nuclearSubset m ν (insert a A)).nuclei) :
    nuclearSubsetInsertLabel m ν a A i = true ↔
      ν (nuclearSubsetEmbedding m ν (insert a A) i) ≠ a := by
  simp [nuclearSubsetInsertLabel]

/-- Map a nucleus of a doubly restricted fragment back to its original label. -/
def nuclearSubsetInsertEmbedding (m : Molecule) (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι)
    (b : Bool) :
    Fin (nuclearFragment (nuclearSubset m ν (insert a A))
      (nuclearSubsetInsertLabel m ν a A) b).nuclei → Fin m.nuclei :=
  fun i => nuclearSubsetEmbedding m ν (insert a A)
    (nuclearFragmentEmbedding (nuclearSubset m ν (insert a A)) (nuclearSubsetInsertLabel m ν a A) b i)

theorem nuclearSubsetInsertEmbedding_injective (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (b : Bool) :
    Function.Injective (nuclearSubsetInsertEmbedding m ν a A b) :=
  (nuclearSubsetEmbedding m ν (insert a A)).injective.comp
    (nuclearFragmentEmbedding (nuclearSubset m ν (insert a A)) (nuclearSubsetInsertLabel m ν a A) b).injective

@[simp]
theorem nuclearSubsetInsert_charge (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (b : Bool)
    (i : Fin (nuclearFragment (nuclearSubset m ν (insert a A))
      (nuclearSubsetInsertLabel m ν a A) b).nuclei) :
    (nuclearFragment (nuclearSubset m ν (insert a A)) (nuclearSubsetInsertLabel m ν a A) b).charge i =
      m.charge (nuclearSubsetInsertEmbedding m ν a A b i) := rfl

@[simp]
theorem nuclearSubsetInsert_configuration_apply (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) (b : Bool)
    (i : Fin (nuclearFragment (nuclearSubset m ν (insert a A))
      (nuclearSubsetInsertLabel m ν a A) b).nuclei) :
    (nuclearFragmentConfiguration (nuclearSubset m ν (insert a A))
      (nuclearSubsetConfiguration m Y ν (insert a A)) (nuclearSubsetInsertLabel m ν a A) b).val i =
      Y.val (nuclearSubsetInsertEmbedding m ν a A b i) := rfl

private theorem nuclearSubsetInsertEmbedding_range (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (b : Bool) :
    Set.range (nuclearSubsetInsertEmbedding m ν a A b) =
      {i | ν i ∈ insert a A ∧ decide (ν i ≠ a) = b} := by
  let M := nuclearSubset m ν (insert a A)
  let e := nuclearSubsetEmbedding m ν (insert a A)
  let σ := nuclearSubsetInsertLabel m ν a A
  let f := nuclearFragmentEmbedding M σ b
  have he : Set.range e = {i | ν i ∈ insert a A} := nuclearSubsetEmbedding_range m ν (insert a A)
  have hf : Set.range f = {i | σ i = b} := nuclearFragmentEmbedding_range M σ b
  ext i
  change (∃ j, e (f j) = i) ↔ ν i ∈ insert a A ∧ decide (ν i ≠ a) = b
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨?_, nuclearFragmentEmbedding_label M σ b j⟩
    have hj : e (f j) ∈ Set.range e := ⟨f j, rfl⟩
    rw [he] at hj
    exact hj
  · rintro ⟨hi, hb⟩
    have hi' : i ∈ Set.range e := he.symm ▸ hi
    obtain ⟨j, rfl⟩ := hi'
    have hj : j ∈ Set.range f := hf.symm ▸ hb
    obtain ⟨k, rfl⟩ := hj
    exact ⟨k, rfl⟩

/-- The new branch of the nested split enumerates exactly the nuclei of
the directly selected new fragment. -/
theorem exists_nuclearSubsetInsert_left_reindex (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) :
    ∃ e : Fin (nuclearFragment (nuclearSubset m ν (insert a A))
        (nuclearSubsetInsertLabel m ν a A) false).nuclei ≃ Fin (nuclearFragment m ν a).nuclei,
      ∀ i, nuclearFragmentEmbedding m ν a (e i) = nuclearSubsetInsertEmbedding m ν a A false i := by
  apply exists_nuclearReindex_of_range_eq (nuclearSubsetInsertEmbedding m ν a A false)
    (nuclearFragmentEmbedding m ν a) (nuclearSubsetInsertEmbedding_injective m ν a A false)
    (nuclearFragmentEmbedding m ν a).injective
  rw [nuclearSubsetInsertEmbedding_range, nuclearFragmentEmbedding_range]
  ext i
  simp only [Set.mem_setOf_eq, decide_eq_false_iff_not, not_not, Finset.mem_insert]
  tauto

/-- The remaining branch of the nested split enumerates exactly the nuclei
of the directly selected smaller subset. -/
theorem exists_nuclearSubsetInsert_right_reindex (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (A : Finset ι) (ha : a ∉ A) :
    ∃ e : Fin (nuclearFragment (nuclearSubset m ν (insert a A))
        (nuclearSubsetInsertLabel m ν a A) true).nuclei ≃ Fin (nuclearSubset m ν A).nuclei,
      ∀ i, nuclearSubsetEmbedding m ν A (e i) = nuclearSubsetInsertEmbedding m ν a A true i := by
  apply exists_nuclearReindex_of_range_eq (nuclearSubsetInsertEmbedding m ν a A true)
    (nuclearSubsetEmbedding m ν A) (nuclearSubsetInsertEmbedding_injective m ν a A true)
    (nuclearSubsetEmbedding m ν A).injective
  rw [nuclearSubsetInsertEmbedding_range, nuclearSubsetEmbedding_range]
  ext i
  simp only [Set.mem_setOf_eq, decide_eq_true_eq, Finset.mem_insert]
  constructor
  · rintro ⟨heq | hi, hne⟩
    · exact (hne heq).elim
    · exact hi
  · intro hi
    exact ⟨Or.inr hi, fun heq => ha (heq ▸ hi)⟩

theorem fragmentEnergyForm_nuclearSubset_univ [Fintype ι] (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {k : ℕ} (ψ : Spinor k) :
    fragmentEnergyForm (nuclearSubset m ν Finset.univ)
      (nuclearSubsetConfiguration m Y ν Finset.univ) k ψ = fragmentEnergyForm m Y k ψ := by
  obtain ⟨e, he⟩ := exists_nuclearSubset_univ_reindex m ν
  refine (fragmentEnergyForm_reindex_nuclei _ _ _ _ e ?_ ?_ ψ).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

theorem fragmentEnergyForm_nuclearSubsetInsert_left (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) {k : ℕ} (ψ : Spinor k) :
    let M := nuclearSubset m ν (insert a A)
    let V := nuclearSubsetConfiguration m Y ν (insert a A)
    let σ := nuclearSubsetInsertLabel m ν a A
    fragmentEnergyForm (nuclearFragment M σ false) (nuclearFragmentConfiguration M V σ false) k ψ =
      fragmentEnergyForm (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) k ψ := by
  dsimp only
  obtain ⟨e, he⟩ := exists_nuclearSubsetInsert_left_reindex m ν a A
  refine (fragmentEnergyForm_reindex_nuclei _ _ _ _ e ?_ ?_ ψ).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

theorem fragmentEnergyForm_nuclearSubsetInsert_right (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) (ha : a ∉ A) {k : ℕ} (ψ : Spinor k) :
    let M := nuclearSubset m ν (insert a A)
    let V := nuclearSubsetConfiguration m Y ν (insert a A)
    let σ := nuclearSubsetInsertLabel m ν a A
    fragmentEnergyForm (nuclearFragment M σ true) (nuclearFragmentConfiguration M V σ true) k ψ =
      fragmentEnergyForm (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A) k ψ := by
  dsimp only
  obtain ⟨e, he⟩ := exists_nuclearSubsetInsert_right_reindex m ν a A ha
  refine (fragmentEnergyForm_reindex_nuclei _ _ _ _ e ?_ ?_ ψ).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

theorem fragmentGroundEnergy_nuclearSubset_univ [Fintype ι] (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (k : ℕ) :
    fragmentGroundEnergy (nuclearSubset m ν Finset.univ)
      (nuclearSubsetConfiguration m Y ν Finset.univ) k = fragmentGroundEnergy m Y k := by
  obtain ⟨e, he⟩ := exists_nuclearSubset_univ_reindex m ν
  refine (fragmentGroundEnergy_reindex_nuclei _ _ _ _ e ?_ ?_ k).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

theorem fragmentGroundEnergy_nuclearSubsetInsert_left (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) (k : ℕ) :
    let M := nuclearSubset m ν (insert a A)
    let V := nuclearSubsetConfiguration m Y ν (insert a A)
    let σ := nuclearSubsetInsertLabel m ν a A
    fragmentGroundEnergy (nuclearFragment M σ false) (nuclearFragmentConfiguration M V σ false) k =
      fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) k := by
  dsimp only
  obtain ⟨e, he⟩ := exists_nuclearSubsetInsert_left_reindex m ν a A
  refine (fragmentGroundEnergy_reindex_nuclei _ _ _ _ e ?_ ?_ k).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

theorem fragmentGroundEnergy_nuclearSubsetInsert_right (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (A : Finset ι) (ha : a ∉ A) (k : ℕ) :
    let M := nuclearSubset m ν (insert a A)
    let V := nuclearSubsetConfiguration m Y ν (insert a A)
    let σ := nuclearSubsetInsertLabel m ν a A
    fragmentGroundEnergy (nuclearFragment M σ true) (nuclearFragmentConfiguration M V σ true) k =
      fragmentGroundEnergy (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A) k := by
  dsimp only
  obtain ⟨e, he⟩ := exists_nuclearSubsetInsert_right_reindex m ν a A ha
  refine (fragmentGroundEnergy_reindex_nuclei _ _ _ _ e ?_ ?_ k).symm
  · exact fun i => congrArg m.charge (he i)
  · exact fun i => congrArg Y.val (he i)

end Isomerization
