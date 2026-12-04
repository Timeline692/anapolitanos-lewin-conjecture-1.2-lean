import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic.FinCases

open Set

namespace Isomerization

set_option warningAsError true

/-- If each of the three labelled pair references can reach a different
one, the three references are in the same path component. -/
theorem joinedIn_three_closePair_references_of_switch
    {X : Type*} [TopologicalSpace X] {S : Set X} (ref : Fin 3 → X)
    (hSwitch : ∀ i, ∃ j, i ≠ j ∧ JoinedIn S (ref i) (ref j)) :
    ∀ i j, JoinedIn S (ref i) (ref j) := by
  intro i j
  obtain ⟨k, hik, hIk⟩ := hSwitch i
  obtain ⟨l, hjl, hJl⟩ := hSwitch j
  by_cases hij : i = j
  · subst j
    exact JoinedIn.refl hIk.source_mem
  by_cases hkj : k = j
  · subst k
    exact hIk
  by_cases hli : l = i
  · subst l
    exact hJl.symm
  have hkl : k = l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  subst l
  exact hIk.trans hJl.symm

/-- Paths joining references of overlapping pairs suffice to join
references of arbitrary pairs, with their original labels. -/
theorem joinedIn_closePair_references_of_shared_label
    {ι X : Type*} [TopologicalSpace X] {S : Set X}
    (ref : ∀ (a b : ι), a ≠ b → X)
    (hSymm : ∀ a b (hab : a ≠ b), JoinedIn S (ref a b hab) (ref b a hab.symm))
    (hShared : ∀ a b c (hab : a ≠ b) (hac : a ≠ c),
      JoinedIn S (ref a b hab) (ref a c hac)) :
    ∀ a b c d (hab : a ≠ b) (hcd : c ≠ d), JoinedIn S (ref a b hab) (ref c d hcd) := by
  intro a b c d hab hcd
  by_cases hac : a = c
  · subst c
    exact hShared a b d hab hcd
  · exact ((hShared a b c hab hac).trans (hSymm a c hac)).trans (hShared c a d (Ne.symm hac) hcd)

end Isomerization
