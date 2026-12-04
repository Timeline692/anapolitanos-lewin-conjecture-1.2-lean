import Isomerization.ClusterDirichletApproximation
import Isomerization.FragmentEnergy
import Isomerization.Allocations
import Isomerization.NuclearFragments

/-!
# Milestone 1-D bridge: from the fixed-occupation spectral bottom to the full molecule

This draft module assembles the part of milestone 1-D that is already proved in
the `Isomerization` library, and makes the remaining distance explicit.

It is *not* part of the `Isomerization` library: it imports only the library
modules it needs (not the root module `Isomerization`), so it is independent of
the root import list and can coexist with a copy of these results inside the
library. Every statement below is fully proved within this file.

Contents
* `abs_sub_le_of_sandwich` — order-theoretic core: `x ≤ y ≤ x + E` gives
  `|x - y| ≤ E`.
* `dirichlet_groundEnergy_twoSided_on_compact` (T1) — uniformly on a compact set
  of separated interior shapes, the full-molecule ground energy and the closed
  Dirichlet ground energy on the multi-cluster interior region differ by at most
  `C * exp (-2 * a * R) / R ^ 2`, in both directions.
* `abs_groundEnergy_sub_closedDirichlet_le` (T3, pointwise form) — the same two
  one-sided inequalities yield the absolute-value bound.
* `groundEnergy_sub_closedDirichlet_le_exp` (T3, uniform form) — the
  absolute-value bound uniformly over a compact set of interior shapes.
* `exists_positive_allocation_gap` (T2) — public restatement of the strict
  positivity of the allocation-landscape gap above the dissociation threshold.
* `multiClusterInteriorRegion_subset_of_le` — extra brick for the next step:
  the multi-cluster interior region is monotone in the radius, the missing half
  of the radius transport between the exponential comparison and the
  sector-selection theorems.
-/

open Set Filter
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### Order-theoretic core of the absolute-value bound -/

/-- If `x ≤ y ≤ x + E`, then `|x - y| ≤ E`. -/
theorem abs_sub_le_of_sandwich {x y E : ℝ} (hxy : x ≤ y) (hyx : y ≤ x + E) : |x - y| ≤ E := by
  rcases le_total (x - y) 0 with h | h
  · rw [abs_of_nonpos h]
    linarith
  · rw [abs_of_nonneg h]
    linarith

/-! ### T1: uniform two-sided Dirichlet approximation of the full ground energy -/

/-- On a compact set of interior shapes with a uniform separation, the Dirichlet
occupation restriction of the full molecule reproduces the isolated spectral
bottom up to an exponentially small error. -/
theorem dirichlet_groundEnergy_twoSided_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hZ : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R →
        groundEnergy m Y ≤
          closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := m.electrons) (4 * R) c) ∧
        closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := m.electrons) (4 * R) c) ≤
          groundEnergy m Y + C * Real.exp (-2 * a * R) / R ^ 2 := by
  obtain ⟨a, L, R₀, C, ha, hL, hR₀, hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact (n := m.electrons) m ν hZ le_rfl hK hne
  refine ⟨a, L, R₀, C, ha, hL, hR₀, hC, fun Q hQ Y c hY hsep R hR => ?_⟩
  obtain ⟨_, hLow, hHigh⟩ := hApprox Q hQ Y c hY hsep R hR
  rw [fragmentGroundEnergy_neutral m Y] at hLow hHigh
  exact ⟨hLow, hHigh⟩

/-! ### T3: the difference of the two spectral bottoms is exponentially small -/

/-- **T3, pointwise form.** The two one-sided inequalities sandwich the full
molecule ground energy against the closed Dirichlet ground energy on the
multi-cluster interior region; hence the absolute value of their difference is
bounded by the same exponential error `C * exp (-2 * a * R) / R ^ 2`. -/
theorem abs_groundEnergy_sub_closedDirichlet_le
    (m : Molecule) (Y : Configuration m) (A : Set (Positions m.electrons)) {a C R : ℝ}
    (hLow : groundEnergy m Y ≤ closedDirichletGroundEnergy m Y A)
    (hHigh : closedDirichletGroundEnergy m Y A ≤
      groundEnergy m Y + C * Real.exp (-2 * a * R) / R ^ 2) :
    |groundEnergy m Y - closedDirichletGroundEnergy m Y A| ≤
      C * Real.exp (-2 * a * R) / R ^ 2 :=
  abs_sub_le_of_sandwich hLow hHigh

/-- **T3, uniform form.** On a compact set of separated interior shapes, the
full-molecule ground energy and the closed Dirichlet ground energy on the
multi-cluster interior region differ, in absolute value, by at most
`C * exp (-2 * a * R) / R ^ 2` for all sufficiently large `R`.

This is the citable form of the already-proved part of milestone 1-D: it turns
the two-sided comparison of T1 into a single absolute-value estimate. -/
theorem groundEnergy_sub_closedDirichlet_le_exp
    (m : Molecule) (ν : Fin m.nuclei → ι) (hZ : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R →
        |groundEnergy m Y -
            closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := m.electrons) (4 * R) c)| ≤
          C * Real.exp (-2 * a * R) / R ^ 2 := by
  obtain ⟨a, L, R₀, C, ha, hL, hR₀, hC, hTwo⟩ :=
    dirichlet_groundEnergy_twoSided_on_compact m ν hZ hK hne
  refine ⟨a, L, R₀, C, ha, hL, hR₀, hC, fun Q hQ Y c hY hsep R hR => ?_⟩
  obtain ⟨hLow, hHigh⟩ := hTwo Q hQ Y c hY hsep R hR
  exact abs_groundEnergy_sub_closedDirichlet_le m Y _ hLow hHigh

/-! ### T2: a public positive gap for the allocation landscape -/

omit [Nonempty ι] in
/-- The allocation landscape above the dissociation threshold has a strictly
positive gap: there is `g > 0` such that every allocation whose isolated energy
lies strictly above the dissociation threshold lies at least `g` above it.

Public restatement of the private theorem `positive_allocation_gap` of
`Isomerization/ClusterOccupationSelection.lean`; since `private` names are not
visible outside their module, the proof is reproduced here on the public API. -/
theorem exists_positive_allocation_gap (e : ι → ℕ → ℝ) (n : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ q : ElectronAllocation ι n,
      dissociationThreshold e n < (∑ j, e j (q.val j)) →
      dissociationThreshold e n + g ≤ ∑ j, e j (q.val j) := by
  classical
  let E (q : ElectronAllocation ι n) := ∑ j, e j (q.val j)
  let T := dissociationThreshold e n
  let V := E '' {q | T < E q}
  have hV : V.Finite := (Set.finite_range E).subset (Set.image_subset_range _ _)
  by_cases hne : V.Nonempty
  · have hmin := hV.isCompact.sInf_mem hne
    have hpos : T < sInf V := by
      obtain ⟨q, hq, hqE⟩ := hmin
      exact hqE ▸ hq
    refine ⟨sInf V - T, sub_pos.mpr hpos, fun q hq => ?_⟩
    have hqE : sInf V ≤ E q := csInf_le hV.bddBelow ⟨q, hq, rfl⟩
    change T + (sInf V - T) ≤ E q
    linarith only [hqE]
  · exact ⟨1, zero_lt_one, fun q hq => (hne ⟨E q, q, hq, rfl⟩).elim⟩

/-! ### Extra brick for the next step: monotonicity of the interior region in the radius -/

omit [Fintype ι] [Nonempty ι] in
/-- The multi-cluster interior region is monotone in the radius. This is the
missing half of the radius transport needed to compose the exponential
Dirichlet comparison (stated at radius `4 * R`) with the sector-selection
theorems (stated at radius `R`); the other half,
`closedDirichletGroundEnergy_le_of_subset`, is already public
(`Isomerization/DirichletSectorVariational.lean`). -/
theorem multiClusterInteriorRegion_subset_of_le {n : ℕ} {R₁ R₂ : ℝ} (h : R₁ ≤ R₂)
    (c : ι → Spatial) :
    multiClusterInteriorRegion (n := n) R₁ c ⊆ multiClusterInteriorRegion (n := n) R₂ c := by
  intro x hx
  rw [mem_multiClusterInteriorRegion] at hx ⊢
  exact fun i => let ⟨a, ha⟩ := hx i; ⟨a, ha.trans_le h⟩

end Isomerization
