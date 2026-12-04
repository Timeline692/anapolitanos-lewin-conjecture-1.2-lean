import Isomerization.FragmentTranslationAxisRayleighCurvature

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 2600000 in
/-- Each normalized axial trial supplies a (C^2) upper support for the
actual rigidly translated nuclear configuration, with contact at zero. -/
theorem exists_closedFragmentTranslationAxisRayleigh_support (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c : ι → Spatial) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) →
      ∀ (u v : sobolevGraphClosure m.electrons), closedMass u = 1 →
      u ∈ closedFragmentGroundSpace m Y m.electrons → (closedMassPair m.electrons u v).re = 0 →
      ∀ (i : ι × Fin 3) (mix : ℝ),
      let F := closedFragmentTranslationAxisRayleigh m Y r c u v i mix
      let U := fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)
      F 0 = groundEnergy m Y ∧ ContDiffOn ℝ 2 F U ∧
        ∀ t ∈ U, closedMass (fragmentTranslationAxisRayleighTrial u v mix t) = 1 ∧
          ∃ Z : Configuration m,
            (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧ groundEnergy m Z ≤ F t := by
  obtain ⟨C₁, hC₁, hSupport⟩ := exists_closedFragmentTranslationEnergyExpectation_groundSupport (ι := ι)
  obtain ⟨C₂, hC₂, hSmooth⟩ :=
    exists_contDiffOn_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (ι := ι) m
  obtain ⟨C₃, hC₃, hMass⟩ := exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (ι := ι)
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c Y ν hSep hCore u v hu hGround hOrth i mix => ?_⟩
  let F := closedFragmentTranslationAxisRayleigh m Y r c u v i mix
  let h := fragmentTranslationCartesianAxis i
  let U := fragmentTranslationAffineLineDomain r C 0 h
  have hSub (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : U ⊆ fragmentTranslationAffineLineDomain r D 0 h :=
    fun _ ht => ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) (t : ℝ) (ht : t ∈ U) :
      (∑ a, ‖(t • h) a‖) ≤ r / (2 * D) := by
    have hT := hSub D hD hle ht
    change (∑ a, ‖((0 : ι → Spatial) + t • h) a‖) < r / (2 * D) at hT
    simpa only [zero_add] using hT.le
  have hNorm (w : sobolevGraphClosure m.electrons) (hw : closedMass w = 1) : ‖formEmbedding m.electrons w‖ = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding] at hw
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hw)
  have hSmallZero : (∑ a, ‖(0 : ι → Spatial) a‖) ≤ r / (2 * C₁) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨_, _, hContact⟩ := hSupport r hr c 0 hSmallZero m Y u (hNorm u hu)
  have hWzero : fragmentTranslationAxisRayleighTrial u v mix 0 = u := by
    simp [fragmentTranslationAxisRayleighTrial]
  have hAmp : ContDiffOn ℝ 2 (fun t : ℝ => mix * t) (fragmentTranslationAffineLineDomain r C₂ 0 h) :=
    contDiffOn_const.mul contDiffOn_id
  have hF : ContDiffOn ℝ 2 F U := by
    have hSmooth' := hSmooth r hr c 0 h Y u v hu hOrth (fun t : ℝ => mix * t) hAmp
    simpa only [F, h, closedFragmentTranslationAxisRayleigh, fragmentTranslationAxisRayleighTrial, zero_add] using
      hSmooth'.mono (hSub C₂ hC₂ ((le_max_left _ _).trans (le_max_right _ _)))
  refine ⟨?_, hF, ?_⟩
  · simpa only [closedFragmentTranslationAxisRayleigh, zero_smul, hWzero] using hContact rfl hGround
  · intro t ht
    let w := fragmentTranslationAxisRayleighTrial u v mix t
    have hw : closedMass w = 1 :=
      (hMass r hr c (t • h) (hSmall C₃ hC₃ ((le_max_right _ _).trans (le_max_right _ _)) t ht)
        m Y u v hu hOrth (mix * t)).1
    obtain ⟨hBij, hUpper, _⟩ := hSupport r hr c (t • h) (hSmall C₁ hC₁ (le_max_left _ _) t ht) m Y w (hNorm w hw)
    refine ⟨hw, fragmentTranslationImageConfiguration r c (t • h) Y hBij.injective, ?_, hUpper⟩
    exact fun j => fragmentTranslationImageConfiguration_eq_add_fragment m Y ν r hr c (t • h)
      hSep hCore hBij.injective j

/-- The trial supports are simultaneous on the Cartesian axes. Their total
curvature has the quantitative negative bound from the single mixed axis. -/
theorem exists_closedFragmentTranslationAxisRayleigh_negative_supports (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1, ∀ (c : ι → Spatial) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) →
      ∀ (u v : sobolevGraphClosure m.electrons), closedMass u = 1 →
      u ∈ closedFragmentGroundSpace m Y m.electrons → (closedMassPair m.electrons u v).re = 0 →
      ∀ (selected : ι × Fin 3) (κ : ℕ), κ ≤ 4 → ∀ β > 0, ∀ D ≥ 0,
      β / r ^ κ ≤ deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentTranslationCartesianAxis selected) u v) 0 →
      closedFragmentTranslationEnergyExpectation m Y r c 0 v -
        closedMass v * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D →
      (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c
        (t • fragmentTranslationCartesianAxis i) u) 0) ≤ (β / (D + 1)) * β / r ^ (2 * κ) →
      let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u v i
        (fragmentTranslationAxisRayleighMix selected i β D r κ)
      (∀ i : ι × Fin 3, F i 0 = groundEnergy m Y ∧ ContDiffOn ℝ 2 (F i)
          (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
          ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
            closedMass (fragmentTranslationAxisRayleighTrial u v (fragmentTranslationAxisRayleighMix selected i β D r κ) t) = 1 ∧
            ∃ Z : Configuration m,
              (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧ groundEnergy m Z ≤ F i t) ∧
        (∑ i, iteratedDeriv 2 (F i) 0) ≤ -((β / (D + 1)) * β / r ^ 8) := by
  obtain ⟨C, hC, hAll⟩ := exists_closedFragmentTranslationAxisRayleigh_support (ι := ι) m
  refine ⟨C, hC, fun r hr c Y ν hSep hCore u v hu hGround hOrth selected κ hκ β hβ D hD hSlope hDefect hTrace => ?_⟩
  exact ⟨fun i => hAll r (zero_lt_one.trans_le hr) c Y ν hSep hCore u v hu hGround hOrth i _,
    sum_iteratedDeriv_two_closedFragmentTranslationAxisRayleigh_le_neg m Y hr c u v hu hOrth
      selected hκ hβ hD hSlope hDefect hTrace⟩

end Isomerization
