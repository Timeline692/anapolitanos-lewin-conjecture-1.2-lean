import Isomerization.NeutralPointChargeSector

open Metric
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Only unselected repulsive terms require separation for an upper bound
on the Coulomb sum. The selected ordered terms retain their exact values. -/
theorem pointChargeEnergy_le_selected_add_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (P : Finset (ι × ι)) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ a b, a ≠ b → (a, b) ∉ P → 0 < q a * q b → δ ≤ dist (x a) (x b)) :
    pointChargeEnergy q x ≤
      (∑ p ∈ P, q p.1 * q p.2 / dist (x p.1) (x p.2)) / 2 +
        (∑ p : ι × ι, |q p.1 * q p.2| / δ) / 2 := by
  let E (p : ι × ι) := q p.1 * q p.2 / dist (x p.1) (x p.2)
  let A := (Finset.univ : Finset (ι × ι)) \ P
  have hSplit : (∑ p ∈ A, E p) + (∑ p ∈ P, E p) = ∑ p, E p :=
    Finset.sum_sdiff (Finset.subset_univ P)
  have hRest : (∑ p ∈ A, E p) ≤ ∑ p : ι × ι, |q p.1 * q p.2| / δ := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => div_nonneg (abs_nonneg _) hδ.le))
    apply Finset.sum_le_sum
    rintro ⟨a, b⟩ hp
    by_cases hab : a = b
    · subst b
      simp only [E, dist_self, div_zero]
      positivity
    by_cases hq : 0 < q a * q b
    · have hδd := hSep a b hab (Finset.mem_sdiff.mp hp).2 hq
      exact (div_le_div_of_nonneg_right (le_abs_self _) dist_nonneg).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hδ hδd)
    · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hq) dist_nonneg).trans
        (div_nonneg (abs_nonneg _) hδ.le)
  change (∑ p, E p) / 2 ≤ (∑ p ∈ P, E p) / 2 + _
  rw [← hSplit]
  linarith only [hRest]

end Isomerization
