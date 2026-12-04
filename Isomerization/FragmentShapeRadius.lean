import Isomerization.AssignmentDipoleSourceBridge

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The radius of a fragment is a property of the fixed nuclear shapes and not
of the separation: being an exact translate of a reference shape bounds every
nucleus distance to its own centre by a constant that does not see the centres
at all.

The hypotheses `hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10` used throughout the
occupation estimates are weak bounds: they grow with the separation, so a
sixth-moment bound taken at `r / 10` would also grow. The source estimates need
a count that is uniform in the separation, and this is the count the reference
shapes provide. -/
def shapeRadius (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) : ℝ :=
  max (∑ i, ‖Z₁.val i‖) (∑ i, ‖Z₂.val i‖)

theorem shapeRadius_nonneg (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) : 0 ≤ shapeRadius m ν Z₁ Z₂ := by
  unfold shapeRadius
  have h₁ : (0 : ℝ) ≤ ∑ i, ‖Z₁.val i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  exact h₁.trans (le_max_left _ _)

/-- Every nucleus of a translated fragment sits within the shape radius of the
fragment centre. The constant depends on the reference shapes only. -/
theorem dist_le_shapeRadius (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (c : Bool → Spatial)
    (h₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (h₂ : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true) Z₂) :
    ∀ j, dist (Y.val j) (c (ν j)) ≤ shapeRadius m ν Z₁ Z₂ := by
  classical
  have key : ∀ (a : Bool) (i : Fin (nuclearFragment m ν a).nuclei),
      dist (Y.val (nuclearFragmentEmbedding m ν a i)) (c a) ≤ shapeRadius m ν Z₁ Z₂ := by
    intro a i
    cases a
    · have hz : Y.val (nuclearFragmentEmbedding m ν false i) = Z₁.val i + c false := by
        have h' : (nuclearFragmentConfiguration m Y ν false).val i
            = (translate (nuclearFragment m ν false) (c false) Z₁).val i := by rw [h₁]
        rw [nuclearFragmentConfiguration_apply] at h'
        simpa only [translate] using h'
      rw [hz, dist_eq_norm, add_sub_cancel_right]
      exact (Finset.single_le_sum (f := fun i => ‖Z₁.val i‖)
        (fun i _ => norm_nonneg (Z₁.val i)) (Finset.mem_univ i)).trans (le_max_left _ _)
    · have hz : Y.val (nuclearFragmentEmbedding m ν true i) = Z₂.val i + c true := by
        have h' : (nuclearFragmentConfiguration m Y ν true).val i
            = (translate (nuclearFragment m ν true) (c true) Z₂).val i := by rw [h₂]
        rw [nuclearFragmentConfiguration_apply] at h'
        simpa only [translate] using h'
      rw [hz, dist_eq_norm, add_sub_cancel_right]
      exact (Finset.single_le_sum (f := fun i => ‖Z₂.val i‖)
        (fun i _ => norm_nonneg (Z₂.val i)) (Finset.mem_univ i)).trans (le_max_right _ _)
  intro j
  have hjmem : j ∈ nuclearFragmentIndices m ν (ν j) := by
    rw [mem_nuclearFragmentIndices]
  have hrange : Set.range (nuclearFragmentEmbedding m ν (ν j)) =
      (nuclearFragmentIndices m ν (ν j) : Set (Fin m.nuclei)) := by
    rw [nuclearFragmentEmbedding, Finset.range_orderEmbOfFin]
  have hmem : j ∈ Set.range (nuclearFragmentEmbedding m ν (ν j)) := by
    rw [hrange]
    exact Finset.mem_coe.mpr hjmem
  obtain ⟨i, hi⟩ := hmem
  have hthis := key (ν j) i
  rwa [hi] at hthis

end Isomerization
