import Isomerization.GroundFragmentTranslationTraceBudget
import Isomerization.FragmentTranslationAxisRayleighAbsoluteSupport
import Isomerization.DissociationUpper

open Set Metric
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A bounded-energy physical mixed-force witness gives the negative
basis-line upper supports at the scale required for the sixth-order exit.
At large separation the unperturbed trace condition follows from the
ground-state tail estimate on the compact shape family. -/
theorem uniform_ground_fragmentTranslation_negative_axis_supports_of_mixed_bound
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    (β D : ℝ) (hβ : 0 < β) (hD : 0 ≤ D) :
    ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧ ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (u v : sobolevGraphClosure m.electrons),
      IsClosedFragmentGroundMinimizer m Y m.electrons u → (closedMassPair m.electrons u v).re = 0 →
      ∀ (selected : ι × Fin 3) (κ : ℕ), κ ≤ 4 →
      β / r ^ κ ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentTranslationCartesianAxis selected) u v) 0| →
      closedFragmentTranslationEnergyExpectation m Y r c 0 v -
        closedMass v * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D →
      ∃ F : (ι × Fin 3) → ℝ → ℝ,
        (∀ i, F i 0 = groundEnergy m Y ∧
          ContDiffOn ℝ 2 (F i) (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
          ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
          ∃ Z : Configuration m,
            (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧
              groundEnergy m Z ≤ F i t) ∧
        (∑ i, iteratedDeriv 2 (F i) 0) ≤ -((β / (D + 1)) * β / r ^ 8) := by
  let η := (β / (D + 1)) * β
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨R₀, hR₀, hT⟩ :=
    uniform_ground_closedFragmentTranslationEnergyExpectation_trace_le_budget_on_compact m ν hn hK hne η hη
  obtain ⟨B, _hB, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  obtain ⟨C, hC, hTrial⟩ :=
    exists_closedFragmentTranslationAxisRayleigh_negative_supports_abs (ι := ι) m
  let R := max R₀ (8 * B)
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  refine ⟨C, R, hC, hR, ?_⟩
  intro r hr Q hQ Y c hY hSep u v hu hOrth selected κ hκ hMixed hDefect
  have hr₁ : 1 ≤ r := hR.trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hGround : u ∈ closedFragmentGroundSpace m Y m.electrons := by
    apply (mem_closedFragmentGroundSpace_iff_form_eq m Y u).mpr
    rw [hMass, mul_one, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one
      m Y m.electrons (coulombFormShift m m.electrons) u hMass]
    exact hu.2
  have hNuc (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
    have h := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hY j)
    exact h.trans ((le_div_iff₀ (by norm_num)).mpr (by
      have hBr := (le_max_right R₀ (8 * B)).trans hr
      linarith only [hBr]))
  have hT' := hT r ((le_max_left R₀ (8 * B)).trans hr) Q hQ Y c hY hSep u hu
  have hPow : r ^ (2 * κ) ≤ r ^ (8 : ℕ) := pow_le_pow_right₀ hr₁ (by omega)
  have hBudget : η / r ^ (8 : ℕ) ≤ η / r ^ (2 * κ) :=
    div_le_div_of_nonneg_left hη.le (pow_pos hr₀ _) hPow
  have hTrace : (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation
      m Y r c (t • fragmentTranslationCartesianAxis i) u) 0) ≤ η / r ^ (2 * κ) := by
    let A := ∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation
      m Y r c (t • fragmentTranslationCartesianAxis i) u) 0
    have hTrans (i : ι × Fin 3) (t : ℝ) : t • fragmentTranslationCartesianAxis i =
        fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ i) := by
      funext j
      ext l
      rfl
    have hAbs : |A| ≤ η / r ^ (8 : ℕ) := by simpa only [A, hTrans] using hT'
    exact (le_abs_self A).trans (hAbs.trans hBudget)
  obtain ⟨w, _, hSupports, hCurv⟩ :=
    hTrial r hr₁ c Y ν hSep hNuc u v hMass hGround hOrth selected κ hκ β hβ D hD hMixed hDefect hTrace
  let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u w i
    (fragmentTranslationAxisRayleighMix selected i β D r κ)
  refine ⟨F, ?_, hCurv⟩
  intro i
  obtain ⟨h0, hSmooth, hUp⟩ := hSupports i
  exact ⟨h0, hSmooth, fun t ht => (hUp t ht).2⟩

end Isomerization
