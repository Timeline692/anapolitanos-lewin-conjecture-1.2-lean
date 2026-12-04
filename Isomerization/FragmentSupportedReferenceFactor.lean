import Isomerization.FragmentCoreSupportMargin

open Filter Set
open scoped Topology

noncomputable section
namespace Isomerization

set_option maxHeartbeats 4500000 in
/-- An isolated bound neutral or positive fragment has smooth normalized
trials at any prescribed polynomial energy accuracy in balls whose
radii grow linearly with the cutoff parameter. -/
theorem exists_supported_singleFragment_trial_polynomial_margin
    (m : Molecule) (Z : Configuration m) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {κ α : ℝ} (hκ : 0 < κ) (hα : 0 < α) (p : ℕ) :
    ∃ z₀ : ℝ, 1 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ c : Spatial,
      ∃ χ : Spinor n, testState χ ∧
        (∀ s x, χ s x ≠ 0 → ∀ i, dist (x i) c < 4 * (κ * z)) ∧
        fragmentEnergyForm m (translate m c Z) n χ < fragmentGroundEnergy m Z n + α / z ^ p := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let Q (j : Unit) := nuclearFragmentConfiguration m Z ν j
  obtain ⟨a, L, R₀, C, ha, _, _, hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ
      (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  have hRate : Tendsto (fun z : ℝ => z ^ p * Real.exp (-(2 * a * κ) * z) * C) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) (2 * a * κ) (by positivity)).mul_const C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hRate.eventually (eventually_lt_nhds hα))
  let z₀ := max 1 (max T (max (R₀ / κ) (1 / κ)))
  refine ⟨z₀, le_max_left _ _, ?_⟩
  intro z hz c
  let t := κ * z
  have hzPos : 0 < z := zero_lt_one.trans_le ((le_max_left _ _).trans hz)
  have hzRest := (le_max_right (1 : ℝ) _).trans hz
  have hzRoom := (le_max_right T _).trans hzRest
  have ht (b : ℝ) (hb : b / κ ≤ z) : b ≤ t := by
    dsimp only [t]
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp hb
  have htCut : R₀ ≤ t := ht R₀ ((le_max_left _ _).trans hzRoom)
  have htOne : 1 ≤ t := ht 1 ((le_max_right _ _).trans hzRoom)
  obtain ⟨hActive, _, hUpper⟩ := hApprox Q (mem_singleton _) (translate m c Z) (fun _ => c)
    (fun _ => rfl) (fun _ _ h => (h (Subsingleton.elim _ _)).elim) t htCut
  have hLoss : C * Real.exp (-2 * a * t) / t ^ (2 : ℕ) < α / z ^ p := by
    have hNum : C * Real.exp (-2 * a * t) < α / z ^ p := by
      apply (lt_div_iff₀ (pow_pos hzPos _)).mpr
      rw [show -2 * a * t = -(2 * a * κ) * z by dsimp only [t]; ring]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hT z ((le_max_left _ _).trans hzRest)
    exact (div_le_self (mul_nonneg hC (Real.exp_nonneg _))
      (by nlinarith only [htOne, sq_nonneg (t - 1)])).trans_lt hNum
  rw [fragmentGroundEnergy_translate] at hUpper
  obtain ⟨χ, hχ, hSupport, hEnergy⟩ := exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt
    m (translate m c Z) _ hActive (hUpper.trans_lt (add_lt_add_left hLoss _))
  refine ⟨χ, hχ, ?_, hEnergy⟩
  intro s x hx i
  obtain ⟨j, hj⟩ := (mem_multiClusterInteriorRegion (4 * t) (fun _ : Unit => c) x).mp (hSupport s x hx) i
  exact hj

end Isomerization
