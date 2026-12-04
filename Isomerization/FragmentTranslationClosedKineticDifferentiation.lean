import Isomerization.FragmentTranslationKineticDensityDomination
import Isomerization.FragmentTranslationClosedMetricMeasurability
import Isomerization.FragmentTranslationDominatedSecondDerivative

open Set Filter MeasureTheory
open scoped ContDiff BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The fixed-reference kinetic expectation of a closed form-domain state. -/
def closedFragmentTranslationKineticExpectation (r : ℝ) (c y : ι → Spatial)
    (u : sobolevGraphClosure n) : ℝ :=
  ∑ s : Spins n, ∑ i : Fin n, ∫ x, fragmentTranslationClosedMetricDensity r c y u s i x

/-- The first two derivatives of the exact closed kinetic expectation are
obtained by differentiating the fixed-reference density inside the integral.
The expectation is C² along each line in the strict displacement region. -/
theorem exists_closedFragmentTranslationKinetic_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (u : sobolevGraphClosure n),
      let U := {t : ℝ | (∑ a, ‖y a + t • h a‖) < r / (2 * C)}
      let F (v : ℝ) (s : Spins n) (i : Fin n) (x : Positions n) :=
        fragmentTranslationClosedMetricDensity r c (y + v • h) u s i x
      let K := fun v : ℝ => closedFragmentTranslationKineticExpectation r c (y + v • h) u
      ContDiffOn ℝ 2 K U ∧ ∀ t ∈ U,
      HasDerivAt K (∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (fun v => F v s i x) t) t ∧
        HasDerivAt (deriv K)
          (∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (deriv (fun v => F v s i x)) t) t := by
  obtain ⟨C, hC, hDom⟩ := exists_fragmentTranslationClosedMetricDensity_displacement_domination
    (ι := ι) (n := n)
  refine ⟨C, hC, fun r hr c y h u => ?_⟩
  intro U F K
  obtain ⟨D, _hD, hU, hSmall, hPointwise⟩ := hDom r hr c y h
  let J (s : Spins n) (i : Fin n) (v : ℝ) := ∫ x, F v s i x
  let J₁ (s : Spins n) (i : Fin n) (v : ℝ) := ∫ x, deriv (fun a => F a s i x) v
  let J₂ (s : Spins n) (i : Fin n) (v : ℝ) := ∫ x, deriv (deriv (fun a => F a s i x)) v
  have hJ (s : Spins n) (i : Fin n) :
      ContDiffOn ℝ 2 (J s i) U ∧ ∀ v ∈ U,
        HasDerivAt (J s i) (J₁ s i v) v ∧ HasDerivAt (deriv (J s i)) (J₂ s i v) v := by
    have hC₂ (x : Positions n) (a : ℝ) (ha : a ∈ U) :
        ContDiffAt ℝ 2 (fun q => F q s i x) a := (hPointwise u s i x a ha).1.of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hDiffOn (x : Positions n) : ContDiffOn ℝ 2 (fun q => F q s i x) U :=
      fun a ha => (hC₂ x a ha).contDiffWithinAt
    have hW := (integrable_fragmentTranslationKineticGraphWeight u s i).mul_const D
    have hMeas (a : ℝ) (ha : a ∈ U) :
        AEStronglyMeasurable (F a s i) volume ∧
          AEStronglyMeasurable (fun x => deriv (fun q => F q s i x) a) volume ∧
          AEStronglyMeasurable (fun x => deriv (deriv (fun q => F q s i x)) a) volume := by
      obtain ⟨h₁, h₂⟩ := aestronglyMeasurable_fragmentTranslationClosedMetricDensity_parameter_derivatives
        r c y h u s i U hU a ha hSmall hDiffOn
      exact ⟨aestronglyMeasurable_fragmentTranslationClosedMetricDensity r c (y + a • h)
        (hSmall a ha) u s i, h₁, h₂⟩
    have hBound (x : Positions n) (a : ℝ) (ha : a ∈ U) :
        ‖F a s i x‖ ≤ fragmentTranslationKineticGraphWeight u s i x * D ∧
          ‖deriv (fun q => F q s i x) a‖ ≤ fragmentTranslationKineticGraphWeight u s i x * D ∧
          ‖deriv (deriv (fun q => F q s i x)) a‖ ≤ fragmentTranslationKineticGraphWeight u s i x * D := by
      have hDom' := (hPointwise u s i x a ha).2
      change |F a s i x| + |deriv (fun q => F q s i x) a| + |deriv (deriv (fun q => F q s i x)) a| ≤
        fragmentTranslationKineticGraphWeight u s i x * D at hDom'
      simp only [Real.norm_eq_abs]
      exact ⟨by linarith only [hDom', abs_nonneg (deriv (fun q => F q s i x) a),
          abs_nonneg (deriv (deriv (fun q => F q s i x)) a)],
        by linarith only [hDom', abs_nonneg (F a s i x), abs_nonneg (deriv (deriv (fun q => F q s i x)) a)],
        by linarith only [hDom', abs_nonneg (F a s i x), abs_nonneg (deriv (fun q => F q s i x) a)]⟩
    exact ⟨contDiffOn_integral_two_of_dominated hU (fun a => F a s i) hC₂ hW hMeas hBound,
      hasDerivAt_integral_twice_on_open_of_contDiff hU (fun a => F a s i) hC₂ hW hMeas hBound⟩
  refine ⟨?_, ?_⟩
  · exact ContDiffOn.sum (s := Finset.univ) fun s _ =>
      ContDiffOn.sum (s := Finset.univ) fun i _ => (hJ s i).1
  intro t htU
  have hK (v : ℝ) (hv : v ∈ U) :
      HasDerivAt K (∑ s : Spins n, ∑ i : Fin n, J₁ s i v) v :=
    HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hJ s i).2 v hv).1
  have hNear : ∀ᶠ a in 𝓝 t, a ∈ U := hU.mem_nhds htU
  have hK₁ : deriv K =ᶠ[𝓝 t] fun a => ∑ s : Spins n, ∑ i : Fin n, deriv (J s i) a :=
    hNear.mono fun a ha => by
      rw [(hK a ha).deriv]
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_congr rfl fun i _ => ((hJ s i).2 a ha).1.deriv.symm
  refine ⟨hK t htU, ?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ hK₁
  exact HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((hJ s i).2 t htU).2

end Isomerization
