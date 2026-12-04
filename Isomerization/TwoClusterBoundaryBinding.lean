import Isomerization.NuclearFixedShapeRealization

open Filter Set
open scoped Topology

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1800000 in
/-- Binding of two fixed fragments along a single separation direction
places their labelled point at infinity in the closure of the strict
sublevel at the dissociation threshold. -/
theorem twoClusterBoundary_mem_strictClosure_of_rayBinding
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (a b : NuclearClusterIndex x) (hab : a ≠ b) (hTwo : ∀ k, k = a ∨ k = b)
    (e : Spatial) (he : ‖e‖ = 1) (L : ℝ)
    (hBind : ∀ (Y : Configuration m) (centers : NuclearClusterIndex x → Spatial) (r : ℝ),
      L ≤ r → centers b - centers a = r • e →
      (∀ k, nuclearFragmentConfiguration m Y (nuclearClusterLabel x) k =
        translate (nuclearFragment m (nuclearClusterLabel x) k) (centers k) (Q k)) →
      groundEnergy m Y < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons) :
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  classical
  obtain ⟨R, hR, layout, _, hShape, hLimit⟩ := exists_fixedClusterShape_layout x Q hQ
  let r (n : ℕ) := max R L + (n : ℝ)
  let c (n : ℕ) (k : NuclearClusterIndex x) := if k = a then 0 else r n • e
  have hBase (n : ℕ) : max R L ≤ r n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hr (n : ℕ) : 0 < r n := hR.trans_le ((le_max_left _ _).trans (hBase n))
  have hDist (n : ℕ) : Pairwise fun j k => dist (c n j) (c n k) = r n := by
    intro j k hjk
    rcases hTwo j with rfl | rfl <;> rcases hTwo k with rfl | rfl
    · exact (hjk rfl).elim
    · simp only [c, if_pos rfl, if_neg hab.symm, dist_zero_left, norm_smul, he,
        mul_one, Real.norm_eq_abs, abs_of_pos (hr n)]
    · simp only [c, if_pos rfl, if_neg hab.symm, dist_zero_right, norm_smul, he,
        mul_one, Real.norm_eq_abs, abs_of_pos (hr n)]
    · exact (hjk rfl).elim
  let s (n : ℕ) : {centers : NuclearClusterIndex x → Spatial //
      Pairwise fun j k => R ≤ dist (centers j) (centers k)} := ⟨c n,
      fun j k hjk => by
        change R ≤ dist (c n j) (c n k)
        rw [hDist n hjk]
        exact (le_max_left R L).trans (hBase n)⟩
  have hSep (D : ℝ) : ∀ᶠ n in atTop, Pairwise fun j k => D ≤ dist ((s n).val j) ((s n).val k) := by
    obtain ⟨N, hN⟩ := exists_nat_ge D
    refine (eventually_ge_atTop N).mono fun n hn j k hjk => ?_
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change D ≤ dist (c n j) (c n k)
    rw [hDist n hjk]
    exact (hN.trans hn').trans (le_add_of_nonneg_left (hR.le.trans (le_max_left R L)))
  refine mem_closure_of_tendsto (hLimit s hSep) (Eventually.of_forall fun n => ?_)
  refine ⟨anchorConfiguration i (layout (s n)), ?_, rfl⟩
  change groundEnergy m (anchorConfiguration i (layout (s n))).val < _
  rw [groundEnergy_anchorConfiguration]
  exact hBind (layout (s n)) (c n) (r n) ((le_max_right _ _).trans (hBase n))
    (by simp only [c, if_neg hab.symm, if_pos rfl, sub_zero]) (hShape (s n))

end Isomerization
