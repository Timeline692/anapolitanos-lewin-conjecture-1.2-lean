import Isomerization.CoulombExponentialLocalization

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

theorem two_mul_le_farthestClusterDistance_of_mem_exterior
    (c : ι → Spatial) (hn : 0 < n) {R : ℝ} {x : Positions n}
    (hx : x ∈ multiClusterExteriorRegion R c) : 2 * R ≤ farthestClusterDistance c x hn := by
  obtain ⟨i, hi⟩ := hx
  have hnear : 2 * R ≤ nearestClusterDistance c (x i) :=
    Finset.le_inf' _ _ (fun a _ => hi a)
  exact hnear.trans (Finset.le_sup' (fun i => nearestClusterDistance c (x i)) (Finset.mem_univ i))

/-- An exponential spatial moment controls the exterior tail of each
finite family of values or derivatives. -/
theorem lintegral_multiClusterExterior_le_exponentialMoment {α : Type*} [Fintype α]
    (c : ι → Spatial) (hn : 0 < n) {R a : ℝ} (ha : 0 ≤ a) (u : α → SpinorL2 n) :
    (∑ j, ∫⁻ x in multiClusterExteriorRegion R c, ENNReal.ofReal (‖u j x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-4 * a * R)) *
        weightedL2Moment (fun x => Real.exp (a * farthestClusterDistance c x hn)) u := by
  let S := multiClusterExteriorRegion (n := n) R c
  let C := Real.exp (-4 * a * R)
  let f (x : Positions n) := Real.exp (a * farthestClusterDistance c x hn)
  change (∑ j, ∫⁻ x in S, ENNReal.ofReal (‖u j x‖ ^ 2)) ≤
    ENNReal.ofReal C * weightedL2Moment f u
  rw [weightedL2Moment, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let g (x : Positions n) := ENNReal.ofReal (f x ^ 2 * ‖u j x‖ ^ 2)
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal C * g x := by
      refine setLIntegral_mono' (measurableSet_multiClusterExteriorRegion R c) fun x hx => ?_
      have hfar := two_mul_le_farthestClusterDistance_of_mem_exterior c hn hx
      have hweight : 1 ≤ C * f x ^ 2 := by
        dsimp only [C, f]
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hfar ha]
      have hpoint : ‖u j x‖ ^ 2 ≤ C * (f x ^ 2 * ‖u j x‖ ^ 2) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) hweight
      dsimp only [g]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hpoint
    _ = ENNReal.ofReal C * (∫⁻ x in S, g x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * (∫⁻ x, g x) :=
      mul_le_mul_left' (setLIntegral_le_lintegral S g) _

/-- The ground-state values and closed first derivatives have an
exponentially small exterior tail, uniformly on compact cluster shapes. -/
theorem uniform_ground_exponential_exterior_tail_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L M : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ M ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ u : sobolevGraphClosure n,
      IsClosedFragmentGroundMinimizer m Y n u → ∀ R : ℝ,
      (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion R c,
        ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (Real.exp (-4 * a * R) * M) := by
  obtain ⟨a, L, M, ha, hL, hM, hbound⟩ := uniform_ground_exponential_jet_on_compact m ν hn hnZ hK hne
  refine ⟨a, L, M, ha, hL, hM, fun Q hQ Y c hY hsep u hu R => ?_⟩
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact (lintegral_multiClusterExterior_le_exponentialMoment c hn ha.le
    (fun j : JetIndex n => u.val j)).trans (mul_le_mul_left' (hbound Q hQ Y c hY hsep u hu) _)

end Isomerization
