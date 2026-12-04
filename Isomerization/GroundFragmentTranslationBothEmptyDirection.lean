import Isomerization.GroundFragmentTranslationBothEmptyCoulomb
import Isomerization.FragmentTranslationBothEmptyDirection
import Isomerization.FragmentTranslationKineticDirectionalBudget
import Isomerization.FragmentTranslationEnergyHessianTail

open Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

omit [Nonempty ι] [LinearOrder ι] in
private theorem closedFragmentTranslationEnergy_second_derivative_eq
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r)
    (c h : ι → Spatial) (u : sobolevGraphClosure m.electrons) :
    let T := fun t : ℝ => closedFragmentTranslationKineticExpectation r c (t • h) u
    let V := fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
    let E := fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
    ContDiffAt ℝ 2 E 0 ∧ iteratedDeriv 2 E 0 = iteratedDeriv 2 T 0 + iteratedDeriv 2 V 0 := by
  intro T V E
  obtain ⟨C₁, hC₁, hT⟩ := exists_closedFragmentTranslationKinetic_integral_derivatives (ι := ι) (n := m.electrons)
  obtain ⟨C₂, hC₂, hV⟩ := exists_contDiffOn_closedFragmentTranslationCoulombExpectation_affineLine (A := ι)
  have hU (C : ℝ) (hC : 0 < C) : (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C 0 h := by
    simp only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero, Pi.zero_apply,
      norm_zero, Finset.sum_const_zero]
    positivity
  have hTK : ContDiffOn ℝ 2 T (fragmentTranslationAffineLineDomain r C₁ 0 h) := by
    simpa only [T, fragmentTranslationAffineLineDomain, Pi.add_apply, Pi.zero_apply, zero_add] using
      (hT r hr c 0 h u).1
  have hVK : ContDiffOn ℝ 2 V (fragmentTranslationAffineLineDomain r C₂ 0 h) := by
    simpa only [V, zero_add] using hV r hr c 0 h m Y u
  have ht := hTK.contDiffAt ((isOpen_fragmentTranslationAffineLineDomain r C₁ 0 h).mem_nhds (hU C₁ hC₁))
  have hv := hVK.contDiffAt ((isOpen_fragmentTranslationAffineLineDomain r C₂ 0 h).mem_nhds (hU C₂ hC₂))
  exact ⟨ht.add hv, iteratedDeriv_add ht hv⟩

/-- Small inner occupation of the closest pair gives a uniformly negative
C² line of the actual (kinetic plus Coulomb) frozen ground expectation. -/
theorem uniform_ground_fragmentTranslation_negative_line_of_small_occupation
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L₀ R δ γ : ℝ, 1 ≤ L₀ ∧ 1 ≤ R ∧ 0 < δ ∧ 0 < γ ∧
      ∀ L ≥ L₀, ∀ r ≥ R, 2 * L < r → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ →
      ∃ h : ι → Spatial, (∑ j, ‖h j‖) ≤ 2 ∧
        let E (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
        ContDiffAt ℝ 2 E 0 ∧ iteratedDeriv 2 E 0 ≤ -(γ / r ^ 3) := by
  let N := (Fintype.card (ι × Fin 3) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι × Fin 3)
  let γ := 1 / (128 * N)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨L₀, R₁, δ, hL₀, hR₁, hδ, hV⟩ :=
    uniform_ground_fragmentTranslation_coulomb_polarization_le_of_small_occupation m ν hn hK hne
  obtain ⟨R₂, _hR₂, hT⟩ :=
    exists_uniform_ground_closedFragmentTranslationKinetic_directional_budget_on_compact m ν hn hK hne γ hγ
  refine ⟨L₀, max R₁ R₂, δ, γ, hL₀, hR₁.trans (le_max_left _ _), hδ, hγ, ?_⟩
  intro L hL r hr hLr Q hQ Y c hShape hSep a b hab hClosest ha hb u hu hOcc
  have hr₁ : R₁ ≤ r := (le_max_left R₁ R₂).trans hr
  have hr₂ : R₂ ≤ r := (le_max_right R₁ R₂).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR₁.trans hr₁)
  let e := r⁻¹ • (c a - c b)
  have he : ‖e‖ = 1 := by
    have h := (dist_eq_norm (c a) (c b)).symm.trans hClosest
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, h, inv_mul_cancel₀ hr₀.ne']
  have hMixed := hV L hL r hr₁ hLr Q hQ Y c hShape hSep hab hClosest ha hb u hu hOcc
  obtain ⟨h, hh, hNeg⟩ := exists_closedFragmentTranslationCoulomb_curvature_le_of_radial_polarization
    m Y hr₀ c hab e he u (1 / (16 * r ^ 3)) (by positivity) hMixed
  have hAbs := hT r hr₂ Q hQ Y c hShape hSep u hu h hh
  obtain ⟨hSmooth, hEq⟩ := closedFragmentTranslationEnergy_second_derivative_eq m Y hr₀ c h u
  have hBudget : (1 / (16 * r ^ 3)) / (4 * N) = 2 * (γ / r ^ 3) := by dsimp [γ]; ring
  change _ ≤ -((1 / (16 * r ^ 3)) / (4 * N)) at hNeg
  rw [hBudget] at hNeg
  have hKinetic := (le_abs_self _).trans hAbs
  refine ⟨h, hh, hSmooth, ?_⟩
  rw [hEq]
  linarith only [hKinetic, hNeg]

end Isomerization
