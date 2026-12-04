import Isomerization.Allocations

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Complete an underfilled allocation at one fixed fragment. -/
theorem exists_electronAllocation_ge (a₀ : ι) (n : ι → ℕ) {N : ℕ}
    (h : (∑ a, n a) ≤ N) : ∃ q : ElectronAllocation ι N, ∀ a, n a ≤ q.val a := by
  classical
  let q := Function.update n a₀ (n a₀ + (N - ∑ a, n a))
  have hq : ∑ a, q a = N := by
    unfold q
    rw [Finset.sum_update_of_mem (Finset.mem_univ a₀), Finset.sdiff_singleton_eq_erase]
    have hsum := Finset.sum_erase_add Finset.univ n (Finset.mem_univ a₀)
    omega
  refine ⟨⟨q, hq⟩, fun a => ?_⟩
  by_cases ha : a = a₀
  · subst a
    simp [q]
  · simp [q, ha]

/-- The exact allocation threshold is a lower bound for any allocation
with at most the given number of electrons. -/
theorem dissociationThreshold_le_underfull_allocation [Nonempty ι]
    (energy : ι → ℕ → ℝ) (henergy : ∀ a, Antitone (energy a)) {N : ℕ} (n : ι → ℕ)
    (h : (∑ a, n a) ≤ N) :
    dissociationThreshold energy N ≤ ∑ a, energy a (n a) := by
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  obtain ⟨q, hq⟩ := exists_electronAllocation_ge a₀ n h
  exact (dissociationThreshold_le_allocation energy N q).trans
    (Finset.sum_le_sum fun a _ => henergy a (hq a))

/-- Allocations that can leave electrons unassigned. -/
abbrev ElectronAllocationAtMost (ι : Type*) [Fintype ι] (N : ℕ) :=
  {n : ι → ℕ // (∑ a, n a) ≤ N}

def dissociationThresholdAtMost (energy : ι → ℕ → ℝ) (N : ℕ) : ℝ :=
  sInf (Set.range (fun n : ElectronAllocationAtMost ι N => ∑ a, energy a (n.val a)))

theorem dissociationThresholdAtMost_eq [Nonempty ι] (energy : ι → ℕ → ℝ)
    (henergy : ∀ a, Antitone (energy a)) (N : ℕ) :
    dissociationThresholdAtMost energy N = dissociationThreshold energy N := by
  let Q : Set ℝ := Set.range (fun n : ElectronAllocationAtMost ι N => ∑ a, energy a (n.val a))
  have hlower : ∀ x ∈ Q, dissociationThreshold energy N ≤ x := by
    rintro _ ⟨q, rfl⟩
    exact dissociationThreshold_le_underfull_allocation energy henergy q.val q.property
  obtain ⟨m, hm⟩ := dissociationThreshold_attained energy N
  have hmQ : dissociationThreshold energy N ∈ Q := ⟨⟨m.val, m.property.le⟩, hm⟩
  exact le_antisymm (csInf_le ⟨_, hlower⟩ hmQ) (le_csInf ⟨_, hmQ⟩ hlower)

/-- Below total nuclear charge, the last-electron binding inequalities
suffice for the same relaxation bound. -/
theorem dissociationThreshold_le_underfull_of_binding [Nonempty ι]
    (Z : ι → ℕ) (energy : ι → ℕ → ℝ) {N : ℕ} (n : ι → ℕ)
    (bind : ∀ a j, j < Z a → energy a (j + 1) < energy a j)
    (h : (∑ a, n a) ≤ N) (hN : N ≤ ∑ a, Z a) :
    dissociationThreshold energy N ≤ ∑ a, energy a (n a) := by
  let j := ∑ a, n a
  have hstep (d : ℕ) : j + d ≤ (∑ a, Z a) →
      dissociationThreshold energy (j + d) ≤ dissociationThreshold energy j := by
    induction d with
    | zero => simp
    | succ d ih =>
      intro hd
      have hcap : j + d < ∑ a, Z a := by omega
      exact (dissociationThreshold_lt_of_binding Z energy bind hcap).le.trans (ih hcap.le)
  have heq : j + (N - j) = N := Nat.add_sub_of_le h
  have hthreshold := hstep (N - j) (heq.symm ▸ hN)
  rw [heq] at hthreshold
  exact hthreshold.trans (dissociationThreshold_le_allocation energy j ⟨n, rfl⟩)

end Isomerization
