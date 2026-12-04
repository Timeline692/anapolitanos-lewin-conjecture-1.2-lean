import Isomerization.ClosePairSpectatorExactEnergy

open MeasureTheory
open scoped BigOperators ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
private theorem assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (c : ι → Spatial) (a b : ι) {R d : ℝ}
    (hd : 0 < d) (hRd : 4 * R ≤ d) (hDist : d ≤ dist (c a) (c b))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hSupp : ∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell R c σ) (t : Spins n) :
    let W x := assignedFragmentCrossCoulomb m Y ν σ x a b * ‖ψ t x‖ ^ 2
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let C := (2 / d) * A a * A b
    Integrable W ∧ |∫ x, W x| ≤ C * ∫ x, ‖ψ t x‖ ^ 2 := by
  intro W A C
  have hM : Integrable (fun x => ‖ψ t x‖ ^ 2) := continuous_compact_mass_integrable
    (hψ t).1.continuous (hψ t).2
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  have hPoint (x : Positions n) : ‖W x‖ ≤ C * ‖ψ t x‖ ^ 2 := by
    by_cases h : ψ t x = 0
    · simp only [W, h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
    · have hSupp' := hSupp t x h
      rw [show ‖W x‖ = |assignedFragmentCrossCoulomb m Y ν σ x a b| * ‖ψ t x‖ ^ 2 by
        simp only [W, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ t x‖)]]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply abs_assignedFragmentCrossCoulomb_le_of_far m Y ν σ x c a b hd hRd hDist
      intro i
      cases i with
      | inl j => exact hNuc j
      | inr j => exact (hSupp' j).le
  have hW' : Measurable W := by
    dsimp only [W]
    apply Measurable.mul _ (((hψ t).1.continuous.measurable.norm).pow_const _)
    unfold assignedFragmentCrossCoulomb
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    apply measurable_const.mul
    apply Measurable.inv
    have hPos (i : Fin m.nuclei ⊕ Fin n) : Measurable (fun x => moleculeCoulombPosition m Y i x) := by
      cases i with
      | inl j => exact measurable_const
      | inr j => exact measurable_pi_apply j
    exact (hPos i).dist (hPos j)
  have hW := (hM.const_mul C).mono' hW'.aestronglyMeasurable (.of_forall hPoint)
  refine ⟨hW, ?_⟩
  calc
    _ ≤ ∫ x, ‖W x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖ψ t x‖ ^ 2 := integral_mono hW.norm (hM.const_mul C) hPoint
    _ = _ := integral_const_mul _ _

set_option maxHeartbeats 6500000 in
/-- At the same strict contact configuration, subtracting the isolated old
pair and spectator leaves the near-pair expectation, up to the inverse
distance bound for the other spectator interaction. -/
theorem nearPairExpectation_le_groupedSpectator_energy
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b k : ι} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hAll : ∀ i, i = a ∨ i = b ∨ i = k) (g : ι → Bool) (hg : ∀ j, g j = true ↔ j = k)
    {R dNear dFar : ℝ} (hNear : 0 < dNear) (hFar : 0 < dFar)
    (hRN : 4 * R ≤ dNear) (hRF : 4 * R ≤ dFar)
    (hDN : dNear ≤ dist (c a) (c k)) (hDF : dFar ≤ dist (c b) (c k))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) :
    let μ := g ∘ ν
    let S := electronicRegionIndices (some ∘ (g ∘ σ)) false
    ∀ (u : Spinor S.card) (v : Spinor (n - S.card)),
      (∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) →
      (∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t)) → mass u = 1 → mass v = 1 →
      let ψ := clusterProduct S u v
      (∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell R c σ) →
      let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
      (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a k * ‖ψ t x‖ ^ 2) ≤
        unnormalizedFragmentEnergyForm m Y n ψ -
          fragmentEnergyForm (nuclearFragment m μ false) (nuclearFragmentConfiguration m Y μ false) S.card u -
          fragmentEnergyForm (nuclearFragment m μ true) (nuclearFragmentConfiguration m Y μ true) (n - S.card) v +
          (2 / dFar) * A b * A k := by
  intro μ S u v hu hv hMu hMv ψ hSupp A
  let K := (2 / dFar) * A b * A k
  let P (t : Spins n) (x : Positions n) := assignedFragmentCrossCoulomb m Y ν σ x a k * ‖ψ t x‖ ^ 2
  let Q (t : Spins n) (x : Positions n) := assignedFragmentCrossCoulomb m Y ν σ x b k * ‖ψ t x‖ ^ 2
  have hψ := clusterProduct_smooth_compact S hu hv
  have hP (t : Spins n) : Integrable (P t) :=
    (assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound m Y ν σ c a k
      hNear hRN hDN hNuc ψ hψ hSupp t).1
  have hQ (t : Spins n) : Integrable (Q t) ∧ |∫ x, Q t x| ≤ K * ∫ x, ‖ψ t x‖ ^ 2 :=
    assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound m Y ν σ c b k
      hFar hRF hDF hNuc ψ hψ hSupp t
  have hEq := unnormalizedFragmentEnergyForm_groupedSpectator_eq_field m Y ν σ k g hg u v hu hv hMu hMv
  dsimp only at hEq
  have hField : (∑ t : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x k * ‖ψ t x‖ ^ 2) =
      (∑ t, ∫ x, P t x) + ∑ t, ∫ x, Q t x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [assignedFragmentCoulombField_eq_two_pair_cross m Y ν σ _ hab hak hbk hAll, add_mul]
    exact integral_add (hP t) (hQ t).1
  change unnormalizedFragmentEnergyForm m Y n ψ =
    fragmentEnergyForm (nuclearFragment m μ false) (nuclearFragmentConfiguration m Y μ false) S.card u +
    fragmentEnergyForm (nuclearFragment m μ true) (nuclearFragmentConfiguration m Y μ true) (n - S.card) v + _ at hEq
  rw [hField] at hEq
  have hNeg : -K ≤ ∑ t, ∫ x, Q t x := by
    calc
      -K = ∑ t : Spins n, -(K * ∫ x, ‖ψ t x‖ ^ 2) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        change -K = -(K * mass ψ)
        rw [show mass ψ = 1 by dsimp only [ψ]; rw [mass_clusterProduct, hMu, hMv, mul_one], mul_one]
      _ ≤ _ := Finset.sum_le_sum fun t _ => (abs_le.mp (hQ t).2).1
  change (∑ t, ∫ x, P t x) ≤ _ - _ - _ + K
  linarith only [hEq, hNeg]

end Isomerization
