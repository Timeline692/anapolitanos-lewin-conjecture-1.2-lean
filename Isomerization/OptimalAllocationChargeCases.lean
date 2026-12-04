import Isomerization.ClosePairNeutralThreshold

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Distinct allocations of a fixed total electron count differ in both
directions. An ionic allocation at total neutrality therefore has two
fragments with opposite nonzero charges. -/
theorem exists_electronAllocation_lt_and_gt_of_ne
    {n : ℕ} {p q : ElectronAllocation ι n} (h : p ≠ q) :
    (∃ a, p.val a < q.val a) ∧ (∃ b, q.val b < p.val b) := by
  classical
  have oneSide (p q : ElectronAllocation ι n) (hle : ∀ a, p.val a ≤ q.val a) : p = q := by
    by_contra hne
    have hSome : ∃ a, p.val a ≠ q.val a := by
      by_contra! hAll
      exact hne (Subtype.ext (funext hAll))
    obtain ⟨a, ha⟩ := hSome
    have hSum := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => hle b)
      ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hle a) ha⟩
    rw [p.property, q.property] at hSum
    exact (lt_irrefl _) hSum
  constructor
  · by_contra! hNot
    exact h (oneSide q p hNot).symm
  · by_contra! hNot
    exact h (oneSide p q hNot)

/-- Either neutrality strictly wins the allocation problem, or an attained
minimum has an oppositely charged pair. This covers ties with neutrality. -/
theorem strictNeutral_or_exists_optimalAllocation_oppositeCharges
    [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a)
    let q₀ := neutralFragmentAllocation m ν
    (∀ p : ElectronAllocation ι m.electrons, p ≠ q₀ →
      (∑ a, F a (q₀.val a)) < ∑ a, F a (p.val a)) ∨
    ∃ q : ElectronAllocation ι m.electrons, (∑ a, F a (q.val a)) = fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
      ∃ a b : ι, q.val a < (nuclearFragment m ν a).electrons ∧
        (nuclearFragment m ν b).electrons < q.val b := by
  classical
  intro F q₀
  by_cases hStrict : ∀ p : ElectronAllocation ι m.electrons, p ≠ q₀ →
      (∑ a, F a (q₀.val a)) < ∑ a, F a (p.val a)
  · exact Or.inl hStrict
  · right
    have hCharged : ∃ q : ElectronAllocation ι m.electrons, q ≠ q₀ ∧
        (∑ a, F a (q.val a)) = fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
      obtain ⟨q, hq⟩ := dissociationThreshold_attained F m.electrons
      by_cases hEq : q = q₀
      · subst q
        push_neg at hStrict
        obtain ⟨p, hp, hE⟩ := hStrict
        exact ⟨p, hp, le_antisymm (hE.trans_eq hq) (dissociationThreshold_le_allocation F m.electrons p)⟩
      · exact ⟨q, hEq, hq⟩
    obtain ⟨q, hq, hOpt⟩ := hCharged
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_electronAllocation_lt_and_gt_of_ne hq
    exact ⟨q, hOpt, a, b, ha, hb⟩

set_option maxHeartbeats 4200000 in
/-- Strict neutrality of the full allocation descends to the labelled
two-fragment restriction at its exactly reindexed internal shapes. -/
theorem closePairShapeRestriction_strictNeutral_of_full
    [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hStrict : ∀ p : ElectronAllocation ι m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) :
    let M := nuclearSubset m ν {a, b}
    let σ := nuclearSubsetInsertLabel m ν a {b}
    ∀ (ρ : ∀ u : Bool, Fin (nuclearFragment M σ u).nuclei ≃
        Fin (nuclearFragment m ν (closePairFragmentLabel a b u)).nuclei),
      (∀ u j, nuclearFragmentEmbedding m ν (closePairFragmentLabel a b u) (ρ u j) =
        nuclearSubsetInsertEmbedding m ν a {b} u j) →
      let Z := closePairShapeRestriction m ν a b ρ Q
      ∀ p : ElectronAllocation Bool M.electrons, p ≠ neutralFragmentAllocation M σ →
        (∑ u, fragmentGroundEnergy (nuclearFragment M σ u) (Z u) (nuclearFragment M σ u).electrons) <
          ∑ u, fragmentGroundEnergy (nuclearFragment M σ u) (Z u) (p.val u) := by
  intro M σ ρ hρ Z p hp
  let F (d : ι) := fragmentGroundEnergy (nuclearFragment m ν d) (Q d)
  let Ze (d : ι) := (nuclearFragment m ν d).electrons
  let q := neutralFragmentAllocation m ν
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons = Ze (closePairFragmentLabel a b u) :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hEnergy (u : Bool) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k = F (closePairFragmentLabel a b u) k :=
    (fragmentGroundEnergy_reindex_nuclei _ _ (Z u) (Q (closePairFragmentLabel a b u)) (ρ u)
      (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  have hCount : p.val false + p.val true = Ze a + Ze b := by
    rw [add_comm, ← Fintype.sum_bool, p.property]
    exact nuclearSubsetPair_electrons_eq m ν hab
  obtain ⟨s, ha, hb, hs⟩ := exists_electronAllocation_replace_two q hab hCount
  have hS : s ≠ q := by
    intro heq
    apply hp
    apply Subtype.ext
    funext u
    cases u with
    | false => exact ha.symm.trans ((congrArg (fun f : ElectronAllocation ι m.electrons => f.val a) heq).trans
        (hCharge false).symm)
    | true => exact hb.symm.trans ((congrArg (fun f : ElectronAllocation ι m.electrons => f.val b) heq).trans
        (hCharge true).symm)
  have hFull := hStrict s hS
  have hAdjust := hs F
  simp only [Fintype.sum_bool, hEnergy, hCharge, closePairFragmentLabel]
  change (∑ d, F d (q.val d)) < ∑ d, F d (s.val d) at hFull
  change (∑ d, F d (s.val d)) + F a (Ze a) + F b (Ze b) =
    (∑ d, F d (q.val d)) + F a (p.val false) + F b (p.val true) at hAdjust
  linarith only [hFull, hAdjust]

end Isomerization
