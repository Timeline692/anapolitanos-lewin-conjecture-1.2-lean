import Isomerization.FragmentBallCutoffBasis
import Isomerization.FragmentCoreSupportMargin

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Isomerization

private theorem exists_closedMassOn_ball_compl_le {n : ℕ} (u : sobolevGraphClosure n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R ≥ (N : ℝ), closedMassOn (Metric.ball (0 : Positions n) R)ᶜ u ≤ ε := by
  let F (x : Positions n) := ∑ s : Spins n, ‖u.val (s, none) x‖ ^ 2
  have hF : Integrable F := integrable_finset_sum _ fun s _ => spinorL2_integrable_norm_sq _
  have hNonneg (x) : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let balls (k : ℕ) := Metric.ball (0 : Positions n) (k : ℝ)
  have hBalls : (⋃ k, balls k) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨k, by simpa only [balls, Metric.mem_ball, dist_zero_right] using hk⟩
  have hT : Tendsto (fun k => ∫ x in balls k, F x) atTop (𝓝 (∫ x, F x)) := by
    have hMonotone : Monotone balls := fun _ _ h => Metric.ball_subset_ball (by exact_mod_cast h)
    simpa only [hBalls, Measure.restrict_univ] using
      tendsto_setIntegral_of_monotone (s := balls) (fun _ => measurableSet_ball) hMonotone hF.integrableOn
  obtain ⟨N, hN⟩ := (hT.eventually_const_lt (sub_lt_self _ hε)).exists
  refine ⟨N, fun R hR => ?_⟩
  have hB : (∫ x in balls N, F x) ≤ ∫ x in Metric.ball (0 : Positions n) R, F x :=
    setIntegral_mono_set hF.integrableOn (ae_of_all _ hNonneg)
      (ae_of_all _ (Metric.ball_subset_ball hR))
  have hComp := integral_add_compl (μ := volume) measurableSet_ball hF
    (s := Metric.ball (0 : Positions n) R)
  have hEq : closedMassOn (Metric.ball (0 : Positions n) R)ᶜ u =
      ∫ x in (Metric.ball (0 : Positions n) R)ᶜ, F x := by
    exact (integral_finset_sum _ (fun s _ => (spinorL2_integrable_norm_sq (u.val (s, none))).integrableOn)).symm
  rw [hEq]
  linarith only [hN, hB, hComp]

private theorem closedMassOn_le_closedMass {n : ℕ} (u : sobolevGraphClosure n)
    (A : Set (Positions n)) : closedMassOn A u ≤ closedMass u := by
  rw [closedMassOn, closedMass_eq_integral]
  exact Finset.sum_le_sum fun s _ =>
    setIntegral_le_integral (spinorL2_integrable_norm_sq (u.val (s, none))) (ae_of_all _ fun _ => sq_nonneg _)

/-- A strictly bound fragment, including a bound ion or the vacuum,
has smooth normalized supported trials with a quadratic inverse-radius
energy error. -/
theorem exists_supported_fragmentTrial_inverseSquare_of_binding (m : Molecule) (Z : Configuration m)
    {n : ℕ} (hBind : FragmentBindingCondition m Z n) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ R ≥ R₀, ∀ c : Spatial,
      ∃ ψ : Spinor n, testState ψ ∧
        (∀ s x, ψ s x ≠ 0 → ∀ j, dist (x j) c < 4 * R) ∧
        fragmentEnergyForm m (translate m c Z) n ψ < fragmentGroundEnergy m Z n + C / R ^ 2 := by
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Z n
    (coreMinimizingSeqPhysicalCompact_of_binding m Z hBind)
  obtain ⟨N, hN⟩ := exists_closedMassOn_ball_compl_le u (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨C₀, hC₀, hApprox⟩ := clusterInteriorMultiplier_ground_approximation n
  let R₀ : ℝ := max (1 + Real.log ((n : ℝ) + 1)) (N : ℝ)
  have hLog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hPos : 0 < 1 + Real.log ((n : ℝ) + 1) := by positivity
  have hR₀ : 0 < R₀ := hPos.trans_le (le_max_left _ _)
  refine ⟨4 * C₀ + 1, R₀, by positivity, hR₀, fun R hR c => ?_⟩
  have hRpos := hR₀.trans_le hR
  let v := clusterInteriorMultiplier (fun _ : Unit => (0 : Spatial)) hRpos u
  let A : Set (Positions n) := Metric.ball 0 (4 * R)
  have hv : v ∈ closedDirichletFormDomain A :=
    singleClusterInteriorMultiplier_mem_closedBallFormDomain 0 hRpos ((le_max_left _ _).trans hR) u
  let E := multiClusterExteriorRegion (n := n) (R / 2) (fun _ : Unit => (0 : Spatial))
  have hE : E = (Metric.ball (0 : Positions n) R)ᶜ := by
    ext x
    simp only [E, mem_compl_iff, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hRpos, not_forall,
      not_lt, multiClusterExteriorRegion, mem_setOf_eq, show 2 * (R / 2) = R by ring]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi ()⟩, fun ⟨i, hi⟩ => ⟨i, fun _ => hi⟩⟩
  obtain ⟨hPhys, hExcess, _⟩ := hApprox m Z (fun _ : Unit => (0 : Spatial)) hRpos u hu
  have hSmall : closedMassOn E u ≤ 1 / 4 := by
    rw [hE]
    exact hN R ((le_max_right _ _).trans hR)
  have hDiff : ‖formEmbedding n u - formEmbedding n v‖ ^ 2 ≤ 1 / 4 :=
    hPhys.trans hSmall
  have hL2 : ‖formEmbedding n u - formEmbedding n v‖ ≤ 1 / 2 := by
    nlinarith only [hDiff, norm_nonneg (formEmbedding n u - formEmbedding n v)]
  have hNorm : (1 / 2 : ℝ) ≤ ‖formEmbedding n v‖ := by
    have h := norm_le_insert' (formEmbedding n u) (formEmbedding n v)
    rw [hu.1] at h
    linarith only [h, hL2]
  have hMass : (1 / 4 : ℝ) ≤ closedMass v := by
    rw [closedMass_eq_norm_sq_formEmbedding]
    nlinarith only [hNorm, norm_nonneg (formEmbedding n v)]
  have hMassPos : 0 < closedMass v := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hMass
  have hMassU : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hTail : closedMassOn E u ≤ 1 := (closedMassOn_le_closedMass u E).trans_eq hMassU
  change (closedFragmentGroundExcessPair m Z n v v).re ≤ _ at hExcess
  rw [closedFragmentGroundExcessPair_diag_re] at hExcess
  have hCost : closedFragmentEnergyForm m Z n v - fragmentGroundEnergy m Z n * closedMass v ≤ C₀ / R ^ 2 := by
    simpa only [mul_one] using hExcess.trans (mul_le_mul_of_nonneg_left hTail (by positivity))
  have hRayleigh := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Z hv hMassPos).2
  have hUpper : closedDirichletGroundEnergy m Z A < fragmentGroundEnergy m Z n + (4 * C₀ + 1) / R ^ 2 := by
    refine hRayleigh.trans_lt ((div_lt_iff₀ hMassPos).mpr ?_)
    have hBudget := mul_le_mul_of_nonneg_left hMass (show 0 ≤ (4 * C₀ + 1) / R ^ 2 by positivity)
    have hSlack : 0 < 1 / (4 * R ^ 2) := by positivity
    have hEq : (4 * C₀ + 1) / R ^ 2 * (1 / 4) = C₀ / R ^ 2 + 1 / (4 * R ^ 2) := by ring
    rw [hEq] at hBudget
    rw [add_mul]
    linarith only [hCost, hBudget, hSlack]
  obtain ⟨ψ, hψ, hSupp, hEnergy⟩ := exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt
    m Z A ⟨_, div_energy_mem_dirichletTrialEnergies m Z hv hMassPos⟩ hUpper
  refine ⟨translateSpinor c ψ, translateSpinor_testState hψ c, ?_, ?_⟩
  · intro s x hx j
    have hNear := hSupp s (fun j => x j - c) hx
    have hCoord := (dist_pi_lt_iff (by positivity : 0 < 4 * R)).mp (Metric.mem_ball.mp hNear) j
    simpa only [dist_zero_right, dist_eq_norm, Pi.zero_apply, sub_zero] using hCoord
  · rw [fragmentEnergyForm_translate m Z c hψ]
    exact hEnergy

end Isomerization
