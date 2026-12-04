import Isomerization.FragmentTranslationEnergyHessianTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Any fixed positive inverse-eighth-power budget eventually absorbs the
actual unperturbed translation trace, uniformly in the compact shape family. -/
theorem uniform_ground_closedFragmentTranslationEnergyExpectation_trace_le_budget_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      |∑ k : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationEnergyExpectation m Y r c
          (fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ k)) u) 0| ≤
        η / r ^ 8 := by
  obtain ⟨a, R₀, C, ha, hR₀, _, hTrace⟩ :=
    uniform_ground_closedFragmentTranslationEnergyExpectation_trace_le_exp_on_compact m ν hn hK hne
  have hLim : Tendsto (fun r : ℝ => r ^ (8 : ℕ) * Real.exp (-a * r) * C) atTop (𝓝 0) := by
    simpa only [show (8 : ℝ) = ((8 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 a ha).mul_const C
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hLim.eventually (eventually_lt_nhds hη))
  refine ⟨max R₀ R₁, hR₀.trans (le_max_left _ _), ?_⟩
  intro r hr Q hQ Y c hY hSep u hu
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hr
  have hPos : 0 < r := zero_lt_one.trans_le (hR₀.trans hr₀)
  refine (hTrace r hr₀ Q hQ Y c hY hSep u hu).trans ?_
  apply (le_div_iff₀ (pow_pos hPos _)).mpr
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    (hR₁ r ((le_max_right R₀ R₁).trans hr)).le

end Isomerization
