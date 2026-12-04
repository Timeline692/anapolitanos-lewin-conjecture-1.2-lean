import Isomerization.FragmentTranslationKineticHessianTail
import Isomerization.FragmentTranslationKineticExteriorTail
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

private theorem iteratedDeriv_two_comp_two_mul_at_zero (f : ℝ → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => f (2 * t)) 0 = 4 * deriv (deriv f) 0 := by
  have hFirst : deriv (fun t : ℝ => f (2 * t)) = fun t => 2 * deriv f (2 * t) :=
    funext fun t => by simpa only [smul_eq_mul] using deriv_comp_mul_left 2 f t
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst, deriv_const_mul_field,
    deriv_comp_mul_left 2 (deriv f) 0]
  simp only [mul_zero, smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι]

/-- The actual second derivative at zero in every direction with total
block norm at most two is bounded by the exterior kinetic graph weight. -/
theorem exists_closedFragmentTranslationKinetic_directional_le_exteriorWeight {n : ℕ} :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≥ 1, ∀ (c : ι → Spatial) (u : sobolevGraphClosure n),
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) → ∀ h : ι → Spatial,
      (∑ a, ‖h a‖) ≤ 2 →
      |iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationKineticExpectation r c (t • h) u) 0| ≤
        B * closedFragmentTranslationKineticExteriorWeight r c u := by
  obtain ⟨C, B, hC, hB, hDeriv⟩ :=
    exists_closedFragmentTranslationKinetic_derivatives_le_exteriorWeight (ι := ι) (n := n)
  refine ⟨4 * B, by positivity, fun r hr c u hSep h hh => ?_⟩
  let g := (1 / 2 : ℝ) • h
  let K (t : ℝ) := closedFragmentTranslationKineticExpectation r c (0 + t • g) u
  have hg : (∑ a, ‖g a‖) ≤ 1 := by
    simp only [g, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ← Finset.mul_sum]
    linarith only [hh]
  have hSmall : (∑ a, ‖(0 : ι → Spatial) a + (0 : ℝ) • g a‖) < r / (2 * C) := by
    have hr₀ : 0 < r := zero_lt_one.trans_le hr
    simp only [Pi.zero_apply, zero_smul, add_zero, norm_zero, Finset.sum_const_zero]
    positivity
  have hK : |deriv (deriv K) 0| ≤ B * closedFragmentTranslationKineticExteriorWeight r c u :=
    (hDeriv r hr c 0 g u 0 hSep hg hSmall).2
  have hEq : (fun t : ℝ => closedFragmentTranslationKineticExpectation r c (t • h) u) =
      fun t : ℝ => K (2 * t) := by
    funext t
    have hTime : t • h = (2 * t) • g := by
      dsimp only [g]
      rw [smul_smul, show 2 * t * (1 / 2 : ℝ) = t by ring]
    simp only [K, zero_add, hTime]
  rw [hEq, iteratedDeriv_two_comp_two_mul_at_zero, abs_mul, abs_of_pos (by norm_num : 0 < (4 : ℝ))]
  exact (mul_le_mul_of_nonneg_left hK (by norm_num)).trans_eq (by ring)

/-- For compact rigid fragment shapes, the frozen ground-state kinetic
curvature in any direction of total block norm at most two satisfies any
prescribed positive inverse-cubic budget at sufficiently large separation. -/
theorem exists_uniform_ground_closedFragmentTranslationKinetic_directional_budget_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      ∀ h : ι → Spatial, (∑ a, ‖h a‖) ≤ 2 →
      |iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationKineticExpectation r c (t • h) u) 0| ≤ η / r ^ 3 := by
  obtain ⟨B, hB, hDir⟩ := exists_closedFragmentTranslationKinetic_directional_le_exteriorWeight
    (ι := ι) (n := m.electrons)
  obtain ⟨a, L, M, ha, _, _, hTail⟩ := uniform_ground_fragmentTranslationKineticExteriorWeight_le_exp_on_compact
    (n := m.electrons) m ν hn le_rfl hK hne
  have hLim : Tendsto (fun r : ℝ => r ^ (3 : ℕ) * Real.exp (-a * r) * (B * M)) atTop (𝓝 0) := by
    simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 a ha).mul_const (B * M)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hLim.eventually (eventually_lt_nhds hη))
  let R := max (max 1 L) R₀
  have hR : 1 ≤ R := (le_max_left 1 L).trans (le_max_left _ _)
  refine ⟨R, hR, fun r hr Q hQ Y c hY hSep u hu h hh => ?_⟩
  have hr₁ : 1 ≤ r := hR.trans hr
  have hrL : L ≤ r := ((le_max_right 1 L).trans (le_max_left _ _ : max 1 L ≤ R)).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hTail' := hTail Q hQ Y c hY (fun j k hjk => hrL.trans (hSep j k hjk)) u hu r
  refine (hDir r hr₁ c u hSep h hh).trans ((mul_le_mul_of_nonneg_left hTail' hB).trans ?_)
  apply (le_div_iff₀ (pow_pos hr₀ _)).mpr
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hR₀ r ((le_max_right _ _ : R₀ ≤ R).trans hr)).le

end Isomerization
