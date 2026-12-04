import Isomerization.FragmentTranslationKineticExterior
import Isomerization.FragmentTranslationClosedKineticDifferentiation
import Isomerization.ClosedFragmentTranslationCoulombTrace

open Set MeasureTheory Filter
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private theorem abs_spin_sum_integral_le_kineticExterior
    (r : ℝ) (c : ι → Spatial) (u : sobolevGraphClosure n)
    (P : Spins n → Fin n → Positions n → ℝ) (B : ℝ)
    (hMeas : ∀ s i, AEStronglyMeasurable (P s i) volume)
    (hOff : ∀ s i x, x ∉ fragmentTranslationCoreExterior r c i → P s i x = 0)
    (hBound : ∀ s i x, |P s i x| ≤ fragmentTranslationKineticGraphWeight u s i x * B) :
    |∑ s : Spins n, ∑ i : Fin n, ∫ x, P s i x| ≤
      B * closedFragmentTranslationKineticExteriorWeight r c u := by
  have hComponent (s : Spins n) (i : Fin n) :
      |∫ x, P s i x| ≤ B * ∫ x in fragmentTranslationCoreExterior r c i,
        fragmentTranslationKineticGraphWeight u s i x := by
    let S := fragmentTranslationCoreExterior r c i
    have hSet : MeasurableSet S := (isClosed_fragmentTranslationCoreExterior r c i).measurableSet
    have hEq : (∫ x, P s i x) = ∫ x in S, P s i x := by
      rw [← integral_indicator hSet]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, hOff s i x hx]
    have hW := (integrable_fragmentTranslationKineticGraphWeight u s i).mul_const B
    have hP : Integrable (P s i) :=
      hW.mono' (hMeas s i) (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hBound s i x)
    rw [hEq, ← integral_const_mul]
    apply abs_integral_le_integral_abs.trans
    exact integral_mono_ae hP.abs.integrableOn
      ((integrable_fragmentTranslationKineticGraphWeight u s i).const_mul B).integrableOn
      (ae_restrict_of_ae (Eventually.of_forall fun x => by
        simpa only [mul_comm] using hBound s i x))
  calc
    _ ≤ ∑ s : Spins n, |∑ i : Fin n, ∫ x, P s i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Spins n, ∑ i : Fin n, B *
          ∫ x in fragmentTranslationCoreExterior r c i, fragmentTranslationKineticGraphWeight u s i x :=
      Finset.sum_le_sum fun s _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => hComponent s i)
    _ = _ := by simp only [closedFragmentTranslationKineticExteriorWeight, Finset.mul_sum]

/-- For unit total displacement directions both derivatives of the actual
kinetic expectation are bounded by a uniform multiple of the exterior graph
weight. The constant is independent of fragment centres and of the scale r ≥ 1. -/
theorem exists_closedFragmentTranslationKinetic_derivatives_le_exteriorWeight :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ r ≥ 1, ∀ (c y h : ι → Spatial)
      (u : sobolevGraphClosure n) (t : ℝ),
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∑ a, ‖h a‖) ≤ 1 → (∑ a, ‖y a + t • h a‖) < r / (2 * C) →
      let K := fun v : ℝ => closedFragmentTranslationKineticExpectation r c (y + v • h) u
      |deriv K t| ≤ B * closedFragmentTranslationKineticExteriorWeight r c u ∧
        |deriv (deriv K) t| ≤ B * closedFragmentTranslationKineticExteriorWeight r c u := by
  obtain ⟨C₁, B, hC₁, hB, hDom⟩ :=
    exists_fragmentTranslationClosedMetricDensity_uniform_domination (ι := ι) (n := n)
  obtain ⟨C₂, hC₂, hInt⟩ :=
    exists_closedFragmentTranslationKinetic_integral_derivatives (ι := ι) (n := n)
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨C, B, hC, hB, ?_⟩
  intro r hr c y h u t hSep hUnit ht K
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hSmall {C' : ℝ} (hC' : 0 < C') (hLe : C' ≤ C) :
      (∑ a, ‖y a + t • h a‖) < r / (2 * C') :=
    ht.trans_le (div_le_div_of_nonneg_left hr₀.le (by positivity) (by linarith))
  obtain ⟨D, _hD, hCap, hU, hA, hP⟩ := hDom r hr₀ c y h
  let U := {v : ℝ | (∑ a, ‖y a + v • h a‖) < r / (2 * C₁)}
  have ht₁ : t ∈ U := hSmall hC₁ (le_max_left _ _)
  have hDle : D ≤ B := hCap hr hUnit
  let F (s : Spins n) (i : Fin n) (x : Positions n) (v : ℝ) :=
    fragmentTranslationClosedMetricDensity r c (y + v • h) u s i x
  let F₁ (s : Spins n) (i : Fin n) (x : Positions n) := deriv (F s i x) t
  let F₂ (s : Spins n) (i : Fin n) (x : Positions n) := deriv (deriv (F s i x)) t
  have hMeas (s : Spins n) (i : Fin n) :
      AEStronglyMeasurable (F₁ s i) volume ∧ AEStronglyMeasurable (F₂ s i) volume := by
    refine aestronglyMeasurable_fragmentTranslationClosedMetricDensity_parameter_derivatives
      r c y h u s i U hU t ht₁ hA ?_
    intro x v hv
    exact ((hP u s i x v hv).1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffWithinAt
  have hOff (s : Spins n) (i : Fin n) (x : Positions n) (hx : x ∉ fragmentTranslationCoreExterior r c i) :
      F₁ s i x = 0 ∧ F₂ s i x = 0 :=
    fragmentTranslationClosedMetricDensity_derivatives_eq_zero_on_core r hr₀ c y h hSep u s i x hx t
  have hBound (s : Spins n) (i : Fin n) (x : Positions n) :
      |F₁ s i x| ≤ fragmentTranslationKineticGraphWeight u s i x * B ∧
        |F₂ s i x| ≤ fragmentTranslationKineticGraphWeight u s i x * B := by
    have hPt := (hP u s i x t ht₁).2
    change |F s i x t| + |F₁ s i x| + |F₂ s i x| ≤
      fragmentTranslationKineticGraphWeight u s i x * D at hPt
    have hDB := mul_le_mul_of_nonneg_left hDle (fragmentTranslationKineticGraphWeight_nonneg u s i x)
    exact ⟨(by linarith only [hPt, abs_nonneg (F s i x t), abs_nonneg (F₂ s i x)] :
        |F₁ s i x| ≤ fragmentTranslationKineticGraphWeight u s i x * D).trans hDB,
      (by linarith only [hPt, abs_nonneg (F s i x t), abs_nonneg (F₁ s i x)] :
        |F₂ s i x| ≤ fragmentTranslationKineticGraphWeight u s i x * D).trans hDB⟩
  obtain ⟨h₁, h₂⟩ := (hInt r hr₀ c y h u).2 t (hSmall hC₂ (le_max_right _ _))
  have hK₁ : deriv K t = ∑ s : Spins n, ∑ i : Fin n, ∫ x, F₁ s i x := h₁.deriv
  have hK₂ : deriv (deriv K) t = ∑ s : Spins n, ∑ i : Fin n, ∫ x, F₂ s i x := h₂.deriv
  rw [hK₁, hK₂]
  exact ⟨abs_spin_sum_integral_le_kineticExterior r c u F₁ B (fun s i => (hMeas s i).1)
      (fun s i x hx => (hOff s i x hx).1) (fun s i x => (hBound s i x).1),
    abs_spin_sum_integral_le_kineticExterior r c u F₂ B (fun s i => (hMeas s i).2)
      (fun s i x hx => (hOff s i x hx).2) (fun s i x => (hBound s i x).2)⟩

/-- The kinetic translation trace in the physical orthonormal block basis
is uniformly controlled by the exterior reference jet. -/
theorem exists_abs_sum_iteratedDeriv_two_closedFragmentTranslationKineticExpectation_le_exteriorWeight :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ r ≥ 1, ∀ (c y : ι → Spatial)
      (u : sobolevGraphClosure n),
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∑ a, ‖y a‖) < r / (2 * C) →
      |∑ k : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationKineticExpectation r c
          (y + fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ k)) u) 0| ≤
        B * closedFragmentTranslationKineticExteriorWeight r c u := by
  obtain ⟨C, B, hC, hB, hD⟩ :=
    exists_closedFragmentTranslationKinetic_derivatives_le_exteriorWeight (ι := ι) (n := n)
  refine ⟨C, (Fintype.card (ι × Fin 3) : ℝ) * B, hC, by positivity, ?_⟩
  intro r hr c y u hSep hy
  let b := EuclideanSpace.basisFun (ι × Fin 3) ℝ
  have hAxis (k : ι × Fin 3) :
      |iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationKineticExpectation r c (y + fragmentBlockDisplacement (t • b k)) u) 0| ≤
          B * closedFragmentTranslationKineticExteriorWeight r c u := by
    let h := fragmentBlockDisplacement (b k)
    have hUnit : (∑ a, ‖h a‖) ≤ 1 := (sum_norm_fragmentBlockDisplacement_basis k).le
    have hSmall : (∑ a, ‖y a + (0 : ℝ) • h a‖) < r / (2 * C) := by
      simpa only [zero_smul, add_zero] using hy
    have hLine (t : ℝ) : fragmentBlockDisplacement (t • b k) = t • h := by
      funext a
      ext j
      rfl
    calc
      _ = |deriv (deriv (fun t : ℝ =>
        closedFragmentTranslationKineticExpectation r c (y + t • h) u)) 0| := by
        simp only [hLine, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
      _ ≤ _ := (hD r hr c y h u 0 hSep hUnit hSmall).2
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _k : ι × Fin 3, B * closedFragmentTranslationKineticExteriorWeight r c u :=
      Finset.sum_le_sum fun k _ => hAxis k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Isomerization
