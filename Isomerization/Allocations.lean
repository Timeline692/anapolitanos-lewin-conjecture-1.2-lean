import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

open scoped BigOperators

namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem exists_positive_fragment (Z n : ι → ℕ)
    (htotal : ∑ a, n a < ∑ a, Z a) : ∃ a, n a < Z a := by
  by_contra h
  push_neg at h
  exact (not_lt_of_ge (Finset.sum_le_sum fun i _ => h i)) htotal

/-- The allocation step in the ionization argument. The premise is the
single-fragment last-electron binding inequality. -/
theorem add_electron_lowers_fragment_sum [DecidableEq ι] (Z n : ι → ℕ) (energy : ι → ℕ → ℝ)
    (bind : ∀ a k, k < Z a → energy a (k + 1) < energy a k)
    (htotal : ∑ a, n a < ∑ a, Z a) :
    ∃ n' : ι → ℕ, (∑ a, n' a) = (∑ a, n a) + 1 ∧
      (∑ a, energy a (n' a)) < (∑ a, energy a (n a)) := by
  obtain ⟨i, hi⟩ := exists_positive_fragment Z n htotal
  let n' : ι → ℕ := fun a => if a = i then n a + 1 else n a
  have hn : ∀ a, n' a = n a + if a = i then 1 else 0 := by
    intro a
    by_cases h : a = i <;> simp [n', h]
  have hsum : (∑ a, n' a) = (∑ a, n a) + 1 := by
    simp_rw [hn, Finset.sum_add_distrib]
    simp
  have hle : ∀ a ∈ Finset.univ, energy a (n' a) ≤ energy a (n a) := by
    intro a _
    by_cases h : a = i
    · subst a
      simpa [n'] using (bind i (n i) hi).le
    · simp [n', h]
  exact ⟨n', hsum, Finset.sum_lt_sum hle
    ⟨i, Finset.mem_univ _, by simpa [n'] using bind i (n i) hi⟩⟩

/-- Allocations of exactly k electrons among the specified fragment labels. -/
abbrev ElectronAllocation (ι : Type*) [Fintype ι] (k : ℕ) :=
  {n : ι → ℕ // (∑ a, n a) = k}

instance finite_electronAllocation (k : ℕ) : Finite (ElectronAllocation ι k) := by
  let encode (n : ElectronAllocation ι k) (i : ι) : Fin (k + 1) := ⟨n.val i, by
    have hi : n.val i ≤ ∑ j, n.val j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (n.val j)) (Finset.mem_univ i)
    rw [n.property] at hi
    exact Nat.lt_succ_of_le hi⟩
  apply Finite.of_injective encode
  intro n m h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

instance nonempty_electronAllocation [Nonempty ι] (k : ℕ) :
    Nonempty (ElectronAllocation ι k) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨fun j => if j = i then k else 0, by simp⟩⟩

noncomputable def dissociationThreshold (energy : ι → ℕ → ℝ) (k : ℕ) : ℝ :=
  sInf (Set.range (fun n : ElectronAllocation ι k => ∑ a, energy a (n.val a)))

theorem dissociationThreshold_le_allocation (energy : ι → ℕ → ℝ) (k : ℕ)
    (n : ElectronAllocation ι k) :
    dissociationThreshold energy k ≤ ∑ a, energy a (n.val a) :=
  csInf_le (Set.finite_range _).bddBelow ⟨n, rfl⟩

theorem dissociationThreshold_attained [Nonempty ι] (energy : ι → ℕ → ℝ) (k : ℕ) :
    ∃ n : ElectronAllocation ι k, (∑ a, energy a (n.val a)) = dissociationThreshold energy k := by
  let f (n : ElectronAllocation ι k) := ∑ a, energy a (n.val a)
  have h : sInf (Set.range f) ∈ Set.range f :=
    (Set.finite_range f).isCompact.sInf_mem (Set.range_nonempty f)
  exact h

theorem dissociationThreshold_continuous [Nonempty ι] {X : Type*} [TopologicalSpace X]
    (energy : ι → ℕ → X → ℝ) (k : ℕ) (henergy : ∀ a j, Continuous (energy a j)) :
    Continuous (fun x => dissociationThreshold (fun a j => energy a j x) k) := by
  classical
  letI := Fintype.ofFinite (ElectronAllocation ι k)
  let allocationEnergy (n : ElectronAllocation ι k) (x : X) := ∑ a, energy a (n.val a) x
  have hcont := Continuous.finset_inf'_apply
    (s := (Finset.univ : Finset (ElectronAllocation ι k))) Finset.univ_nonempty
    (f := allocationEnergy) (fun n _ => continuous_finset_sum _ fun a _ => henergy a (n.val a))
  convert hcont using 1
  funext x
  obtain ⟨n, hn⟩ := dissociationThreshold_attained (fun a j => energy a j x) k
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun m _ => dissociationThreshold_le_allocation _ _ m
  · exact Finset.inf'_le_of_le _ (Finset.mem_univ n) hn.le

/-- The finite allocation reduction of the cluster ionization gap. The
single-fragment binding inequality remains an explicit premise. -/
theorem dissociationThreshold_lt_of_binding [Nonempty ι]
    (Z : ι → ℕ) (energy : ι → ℕ → ℝ) {k : ℕ}
    (bind : ∀ a j, j < Z a → energy a (j + 1) < energy a j)
    (hk : k < ∑ a, Z a) :
    dissociationThreshold energy (k + 1) < dissociationThreshold energy k := by
  classical
  obtain ⟨n, hn⟩ := dissociationThreshold_attained energy k
  obtain ⟨n', hn', hlt⟩ := add_electron_lowers_fragment_sum Z n.val energy bind
    (by simpa only [n.property] using hk)
  let next : ElectronAllocation ι (k + 1) :=
    ⟨n', hn'.trans (congrArg (· + 1) n.property)⟩
  exact (dissociationThreshold_le_allocation energy (k + 1) next).trans_lt (hlt.trans_eq hn)

end Isomerization
