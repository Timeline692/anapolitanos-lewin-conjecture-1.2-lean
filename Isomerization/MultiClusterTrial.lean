import Isomerization.TwoClusterUpper
import Isomerization.NuclearSubset

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem sumAssignment_card {k l n : ℕ} (e : (Fin k ⊕ Fin l) ≃ Fin n)
    (a b : ι) (σ : Fin l → ι) :
    (Finset.univ.filter fun i => Sum.elim (fun _ => a) σ (e.symm i) = b).card =
      (if a = b then k else 0) + (Finset.univ.filter fun i => σ i = b).card := by
  let g : Fin n → ℕ := fun i => if Sum.elim (fun _ => a) σ (e.symm i) = b then 1 else 0
  rw [Finset.card_filter, Finset.card_filter]
  change (∑ i, g i) = _
  rw [← e.sum_comp g, Fintype.sum_sum_type]
  simp only [g, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split <;> simp_all

private theorem nuclearFragment_electrons_le {α : Type*} (m : Molecule)
    (ν : Fin m.nuclei → α) (a : α) : (nuclearFragment m ν a).electrons ≤ m.electrons := by
  rw [nuclearFragment_electrons_eq, Molecule.electrons]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Combine the normalized fragment trials, retaining each allocation count
in the support of the resulting antisymmetric state. -/
theorem exists_nuclearSubset_trial_energy_le_with_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (region : ι → Set Spatial)
    (hclosed : ∀ a, IsClosed (region a)) (hY : ∀ j, Y.val j ∈ region (ν j))
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ region a, ∀ y ∈ region b, d ≤ dist x y)
    (occ : ι → ℕ) (ψ : ∀ a, Spinor (occ a)) (hψ : ∀ a, testState (ψ a))
    (hSupp : ∀ a s x, ψ a s x ≠ 0 → ∀ i, x i ∈ region a) (A : Finset ι) :
    ∃ v : Spinor (∑ a ∈ A, occ a), testState v ∧
      fragmentEnergyForm (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A)
        (∑ a ∈ A, occ a) v ≤
        (∑ a ∈ A, fragmentEnergyForm (nuclearFragment m ν a)
          (nuclearFragmentConfiguration m Y ν a) (occ a) (ψ a)) +
        (A.card : ℝ) * ((((∑ a, occ a : ℕ) : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) ∧
      ∀ s x, v s x ≠ 0 → ∃ σ : Fin (∑ a ∈ A, occ a) → ι,
        (∀ i, σ i ∈ A) ∧ (∀ b ∈ A, (Finset.univ.filter fun i => σ i = b).card = occ b) ∧
        (∀ i, x i ∈ region (σ i)) := by
  classical
  let T := ∑ a, occ a
  let C := (((T : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d)
  let localEnergy (a : ι) := fragmentEnergyForm (nuclearFragment m ν a)
    (nuclearFragmentConfiguration m Y ν a) (occ a) (ψ a)
  change ∃ v : Spinor (∑ a ∈ A, occ a), testState v ∧
    fragmentEnergyForm (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A)
      (∑ a ∈ A, occ a) v ≤ (∑ a ∈ A, localEnergy a) + (A.card : ℝ) * C ∧
    ∀ s x, v s x ≠ 0 → ∃ σ : Fin (∑ a ∈ A, occ a) → ι,
      (∀ i, σ i ∈ A) ∧ (∀ b ∈ A, (Finset.univ.filter fun i => σ i = b).card = occ b) ∧
      (∀ i, x i ∈ region (σ i))
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    obtain ⟨v, hv⟩ := testState_nonempty 0
    refine ⟨v, hv, ?_, fun _ _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩⟩
    rw [fragmentEnergyForm_vacuum]
    letI : IsEmpty (Fin (nuclearSubset m ν ∅).nuclei) := by
      rw [nuclearSubset_empty_nuclei]
      infer_instance
    simp [nuclearRepulsion, repulsionSum, Finset.univ_eq_empty]
  | @insert a A ha ih =>
    obtain ⟨u, hu, heu, hsu⟩ := ih
    let M := nuclearSubset m ν (insert a A)
    let V := nuclearSubsetConfiguration m Y ν (insert a A)
    let τ := nuclearSubsetInsertLabel m ν a A
    let emb := nuclearSubsetEmbedding m ν (insert a A)
    have hrightClosed : IsClosed (⋃ b ∈ A, region b) :=
      isClosed_biUnion_finset (fun b _ => hclosed b)
    have hN (i j : Fin M.nuclei) (hi : τ i = false) (hj : τ j = true) :
        d ≤ dist (V.val i) (V.val j) := by
      have hi' := (nuclearSubsetInsertLabel_eq_false m ν a A i).mp hi
      have hj' := (nuclearSubsetInsertLabel_eq_true m ν a A j).mp hj
      have hne : ν (emb i) ≠ ν (emb j) := fun h => hj' (h.symm.trans hi')
      exact hsep _ _ hne _ (hY (emb i)) _ (hY (emb j))
    have hregion (x : Spatial) (hx : x ∈ region a) (y : Spatial)
        (hy : y ∈ ⋃ b ∈ A, region b) : d ≤ dist x y := by
      obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
      exact hsep a b (fun h => ha (h ▸ hb)) x hx y hyb
    have htot : occ a + (∑ b ∈ A, occ b) = ∑ b ∈ insert a A, occ b :=
      (Finset.sum_insert ha).symm
    have hsuUnion (s : Spins (∑ b ∈ A, occ b)) (x : Positions (∑ b ∈ A, occ b))
        (hx : u s x ≠ 0) (i : Fin (∑ b ∈ A, occ b)) : x i ∈ ⋃ b ∈ A, region b := by
      obtain ⟨σ, hσ, _, hxσ⟩ := hsu s x hx
      exact Set.mem_iUnion₂.mpr ⟨σ i, hσ i, hxσ i⟩
    obtain ⟨v, hv, hev, hsv⟩ := exists_twoCluster_trial_energy_le_with_assignment M V τ htot
      (hψ a) hu (hclosed a) hrightClosed hd hN hregion (hSupp a) hsuUnion
    refine ⟨v, hv, ?_, fun s x hx => ?_⟩
    · rw [fragmentEnergyForm_nuclearSubsetInsert_left m Y ν a A (ψ a),
        fragmentEnergyForm_nuclearSubsetInsert_right m Y ν a A ha u] at hev
      have hk : occ a ≤ T := Finset.single_le_sum (fun b _ => Nat.zero_le (occ b)) (Finset.mem_univ a)
      have hl : (∑ b ∈ A, occ b) ≤ T := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hM : M.electrons ≤ m.electrons := nuclearFragment_electrons_le _ _ _
      have hq₁ := (nuclearFragment_electrons_le M τ false).trans hM
      have hq₂ := (nuclearFragment_electrons_le M τ true).trans hM
      have heC : ((occ a : ℝ) * (∑ b ∈ A, occ b : ℕ) +
          ((nuclearFragment M τ false).electrons : ℝ) * (nuclearFragment M τ true).electrons) / d ≤ C := by
        apply div_le_div_of_nonneg_right _ hd.le
        rw [pow_two, pow_two]
        exact add_le_add (mul_le_mul (by exact_mod_cast hk) (by exact_mod_cast hl)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_le_mul (by exact_mod_cast hq₁) (by exact_mod_cast hq₂)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hsum : (∑ b ∈ insert a A, localEnergy b) + ((insert a A).card : ℝ) * C =
          localEnergy a + ((∑ b ∈ A, localEnergy b) + (A.card : ℝ) * C) + C := by
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
        ring
      rw [hsum]
      exact hev.trans (add_le_add (add_le_add_left heu _) heC)
    · obtain ⟨e, hleft, hright⟩ := hsv s x hx
      obtain ⟨σ, hσ, hcount, hxσ⟩ := hsu _ _ hright
      refine ⟨fun i => Sum.elim (fun _ => a) σ (e.symm i), ?_, ?_, ?_⟩
      · rintro i
        obtain ⟨j, rfl⟩ := e.surjective i
        simp only [e.symm_apply_apply]
        cases j with
        | inl k => exact Finset.mem_insert_self a A
        | inr k => exact Finset.mem_insert_of_mem (hσ k)
      · intro b hb
        rw [sumAssignment_card]
        by_cases hab : a = b
        · subst b
          have hz : (Finset.univ.filter fun i => σ i = a).card = 0 :=
            Finset.card_filter_eq_zero_iff.mpr (fun i _ h => ha (h ▸ hσ i))
          simp [hz]
        · rw [if_neg hab, zero_add]
          exact hcount b ((Finset.mem_insert.mp hb).resolve_left (fun h => hab h.symm))
      · intro i
        obtain ⟨j, rfl⟩ := e.surjective i
        simp only [e.symm_apply_apply]
        cases j with
        | inl k => exact hSupp a _ _ hleft k
        | inr k => exact hxσ k

/-- Combine fragment trials with the resulting coordinates in the union of
their assigned regions. -/
theorem exists_nuclearSubset_trial_energy_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (region : ι → Set Spatial)
    (hclosed : ∀ a, IsClosed (region a)) (hY : ∀ j, Y.val j ∈ region (ν j))
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ region a, ∀ y ∈ region b, d ≤ dist x y)
    (occ : ι → ℕ) (ψ : ∀ a, Spinor (occ a)) (hψ : ∀ a, testState (ψ a))
    (hSupp : ∀ a s x, ψ a s x ≠ 0 → ∀ i, x i ∈ region a) (A : Finset ι) :
    ∃ v : Spinor (∑ a ∈ A, occ a), testState v ∧
      fragmentEnergyForm (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A)
        (∑ a ∈ A, occ a) v ≤
        (∑ a ∈ A, fragmentEnergyForm (nuclearFragment m ν a)
          (nuclearFragmentConfiguration m Y ν a) (occ a) (ψ a)) +
        (A.card : ℝ) * ((((∑ a, occ a : ℕ) : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) ∧
      ∀ s x, v s x ≠ 0 → ∀ i, x i ∈ ⋃ a ∈ A, region a := by
  obtain ⟨v, hv, he, hA⟩ := exists_nuclearSubset_trial_energy_le_with_assignment m Y ν region
    hclosed hY hd hsep occ ψ hψ hSupp A
  refine ⟨v, hv, he, fun s x hx i => ?_⟩
  obtain ⟨σ, hσ, _, hxσ⟩ := hA s x hx
  exact Set.mem_iUnion₂.mpr ⟨σ i, hσ i, hxσ i⟩

/-- The global trial retains exactly the prescribed occupation count. -/
theorem exists_multiCluster_trial_energy_le_with_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (region : ι → Set Spatial)
    (hclosed : ∀ a, IsClosed (region a)) (hY : ∀ j, Y.val j ∈ region (ν j))
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ region a, ∀ y ∈ region b, d ≤ dist x y)
    (occ : ι → ℕ) (ψ : ∀ a, Spinor (occ a)) (hψ : ∀ a, testState (ψ a))
    (hSupp : ∀ a s x, ψ a s x ≠ 0 → ∀ i, x i ∈ region a) :
    ∃ v : Spinor (∑ a, occ a), testState v ∧
      fragmentEnergyForm m Y (∑ a, occ a) v ≤
        (∑ a, fragmentEnergyForm (nuclearFragment m ν a)
          (nuclearFragmentConfiguration m Y ν a) (occ a) (ψ a)) +
        (Fintype.card ι : ℝ) * ((((∑ a, occ a : ℕ) : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) ∧
      ∀ s x, v s x ≠ 0 → ∃ σ : Fin (∑ a, occ a) → ι,
        (∀ b, (Finset.univ.filter fun i => σ i = b).card = occ b) ∧ (∀ i, x i ∈ region (σ i)) := by
  obtain ⟨v, hv, hev, hA⟩ := exists_nuclearSubset_trial_energy_le_with_assignment m Y ν region
    hclosed hY hd hsep occ ψ hψ hSupp Finset.univ
  rw [fragmentEnergyForm_nuclearSubset_univ m Y ν v, Finset.card_univ] at hev
  refine ⟨v, hv, hev, fun s x hx => ?_⟩
  obtain ⟨σ, _, hσ, hxσ⟩ := hA s x hx
  exact ⟨σ, fun b => hσ b (Finset.mem_univ b), hxσ⟩

/-- The energy of a single global fermionic trial is bounded by the sum of
the cluster trial energies and an inverse-distance error. -/
theorem exists_multiCluster_trial_energy_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (region : ι → Set Spatial)
    (hclosed : ∀ a, IsClosed (region a)) (hY : ∀ j, Y.val j ∈ region (ν j))
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ a b, a ≠ b → ∀ x ∈ region a, ∀ y ∈ region b, d ≤ dist x y)
    (occ : ι → ℕ) (ψ : ∀ a, Spinor (occ a)) (hψ : ∀ a, testState (ψ a))
    (hSupp : ∀ a s x, ψ a s x ≠ 0 → ∀ i, x i ∈ region a) :
    ∃ v : Spinor (∑ a, occ a), testState v ∧
      fragmentEnergyForm m Y (∑ a, occ a) v ≤
        (∑ a, fragmentEnergyForm (nuclearFragment m ν a)
          (nuclearFragmentConfiguration m Y ν a) (occ a) (ψ a)) +
        (Fintype.card ι : ℝ) * ((((∑ a, occ a : ℕ) : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) := by
  obtain ⟨v, hv, hev, _⟩ := exists_nuclearSubset_trial_energy_le m Y ν region hclosed hY hd hsep
    occ ψ hψ hSupp Finset.univ
  rw [fragmentEnergyForm_nuclearSubset_univ m Y ν v, Finset.card_univ] at hev
  exact ⟨v, hv, hev⟩

end Isomerization
