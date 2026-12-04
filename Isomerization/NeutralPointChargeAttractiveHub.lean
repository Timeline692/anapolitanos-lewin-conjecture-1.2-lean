import Isomerization.NeutralPointChargeSector

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

private theorem exists_other_negative_charge_of_two_positive
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (hSum : ∑ i, q i = 0)
    {j a b : ι} (hj : 0 < q j) (ha : 0 < q a) (hb : q b < 0) (hja : j ≠ a)
    (hMax : -q j ≤ q b) : ∃ k, k ≠ a ∧ k ≠ b ∧ q k < 0 := by
  classical
  by_contra! hNone
  let S := (Finset.univ : Finset ι).erase b
  have hNonneg (k : ι) (hk : k ∈ S) : 0 ≤ q k := by
    by_cases hka : k = a
    · simpa only [hka] using ha.le
    · exact hNone k hka (Finset.ne_of_mem_erase hk)
  have hjb : j ≠ b := fun h => (h ▸ hj).not_gt hb
  have hab : a ≠ b := fun h => (h ▸ ha).not_gt hb
  have hSub : ({j, a} : Finset ι) ⊆ S := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ _⟩
    · obtain rfl := Finset.mem_singleton.mp hk
      exact Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have hLower := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun k hk _ => hNonneg k hk)
  rw [Finset.sum_pair hja] at hLower
  have hTotal : (∑ k ∈ S, q k) + q b = 0 :=
    (Finset.sum_erase_add Finset.univ q (Finset.mem_univ b)).trans hSum
  linarith only [hLower, hTotal, ha, hMax]

/-- A maximum-magnitude charge is a hub for the attractive-pair graph.
Every attractive pair omitting the hub is disjoint from some attractive
pair incident to the hub. -/
theorem exists_maximum_charge_attractive_hub {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hSum : ∑ i, q i = 0) (hq : q ≠ 0) :
    ∃ j, q j ≠ 0 ∧ (∀ k, |q k| ≤ |q j|) ∧
      ∀ a b, q a * q b < 0 → a ≠ j → b ≠ j →
        ∃ k, q j * q k < 0 ∧ k ≠ a ∧ k ≠ b := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra! h
    exact hq (funext h)
  obtain ⟨j, _, hMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) (fun k => |q k|) ⟨i, Finset.mem_univ i⟩
  have hj : q j ≠ 0 := abs_pos.mp ((abs_pos.mpr hi).trans_le (hMax i (Finset.mem_univ i)))
  let r (k : ι) := q j * q k
  have hRsum : ∑ k, r k = 0 := by
    change ∑ k, q j * q k = 0
    rw [← Finset.mul_sum, hSum, mul_zero]
  have hRJ : 0 < r j := mul_self_pos.mpr hj
  have hRbound (k : ι) : -r j ≤ r k := by
    have hAbs : |r k| ≤ r j := by
      change |q j * q k| ≤ q j * q j
      rw [abs_mul]
      calc
        _ ≤ |q j| * |q j| := mul_le_mul_of_nonneg_left (hMax k (Finset.mem_univ k)) (abs_nonneg _)
        _ = _ := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    exact (neg_le_neg hAbs).trans (neg_abs_le _)
  refine ⟨j, hj, fun k => hMax k (Finset.mem_univ k), ?_⟩
  intro a b hab ha hb
  have hR : r a * r b < 0 := by
    change (q j * q a) * (q j * q b) < 0
    have h : (q j * q j) * (q a * q b) < 0 := mul_neg_of_pos_of_neg hRJ hab
    convert h using 1
    ring
  rcases mul_neg_iff.mp hR with ⟨hRa, hRb⟩ | ⟨hRa, hRb⟩
  · obtain ⟨k, hka, hkb, hk⟩ :=
      exists_other_negative_charge_of_two_positive r hRsum hRJ hRa hRb ha.symm (hRbound b)
    exact ⟨k, hk, hka, hkb⟩
  · obtain ⟨k, hkb, hka, hk⟩ :=
      exists_other_negative_charge_of_two_positive r hRsum hRJ hRb hRa hb.symm (hRbound a)
    exact ⟨k, hk, hka, hkb⟩

end Isomerization

