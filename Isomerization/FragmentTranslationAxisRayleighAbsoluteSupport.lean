import Isomerization.FragmentTranslationAxisRayleighSupport

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem closedFragmentTranslationEnergyPolarization_neg_right (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : ι → Spatial) (u v : sobolevGraphClosure m.electrons) :
    closedFragmentTranslationEnergyPolarization m Y r c y u (-v) =
      -closedFragmentTranslationEnergyPolarization m Y r c y u v := by
  unfold closedFragmentTranslationEnergyPolarization
  rw [← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Changing the sign of the auxiliary state changes the sign of the mixed
slope and preserves orthogonality, mass and diagonal energy. -/
theorem exists_oriented_closedFragmentTranslationAxisRayleigh_auxiliary
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : ι → Spatial)
    (u v : sobolevGraphClosure m.electrons) (hOrth : (closedMassPair m.electrons u v).re = 0)
    (selected : ι × Fin 3) :
    let slope (w : sobolevGraphClosure m.electrons) := deriv (fun t : ℝ =>
      closedFragmentTranslationEnergyPolarization m Y r c (t • fragmentTranslationCartesianAxis selected) u w) 0
    let J := closedFragmentTranslationEnergyExpectation m Y r c 0
    ∃ w : sobolevGraphClosure m.electrons, (w = v ∨ w = -v) ∧ (closedMassPair m.electrons u w).re = 0 ∧
      closedMass w = closedMass v ∧ J w = J v ∧ slope w = |slope v| := by
  let slope (w : sobolevGraphClosure m.electrons) := deriv (fun t : ℝ =>
    closedFragmentTranslationEnergyPolarization m Y r c (t • fragmentTranslationCartesianAxis selected) u w) 0
  let J := closedFragmentTranslationEnergyExpectation m Y r c 0
  by_cases hNonneg : 0 ≤ slope v
  · exact ⟨v, Or.inl rfl, hOrth, rfl, rfl, (abs_of_nonneg hNonneg).symm⟩
  have hOrth' : (closedMassPair m.electrons u (-v)).re = 0 := by
    rw [map_neg, Complex.neg_re, hOrth, neg_zero]
  have hMass : closedMass (-v) = closedMass v := by
    simp only [closedMass_eq_norm_sq_formEmbedding, map_neg, norm_neg]
  have hJ : J (-v) = J v := by
    obtain ⟨C, hC, hQuad⟩ := exists_closedFragmentTranslationEnergyExpectation_real_quadratic (ι := ι)
    have hZero : (∑ a, ‖(0 : ι → Spatial) a‖) ≤ r / (2 * C) := by
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
      positivity
    have h := hQuad r hr c 0 hZero m Y v v (-1) 0
    change J (((-1 : ℝ) : ℂ) • v + ((0 : ℝ) : ℂ) • v) =
      (-1 : ℝ) ^ 2 * J v + 2 * (-1) * 0 * closedFragmentTranslationEnergyPolarization m Y r c 0 v v +
        (0 : ℝ) ^ 2 * J v at h
    simpa [Complex.ofReal_neg, neg_smul] using h
  have hNeg : slope (-v) = -slope v := by
    dsimp only [slope]
    simp only [closedFragmentTranslationEnergyPolarization_neg_right, deriv.fun_neg]
  exact ⟨-v, Or.inr rfl, hOrth', hMass, hJ, hNeg.trans (abs_of_neg (lt_of_not_ge hNonneg)).symm⟩

/-- The selected slope may have either sign. A sign choice for the
auxiliary state gives the actual rigid supports and the same curvature
bound. No other Cartesian axis uses the auxiliary state. -/
theorem exists_closedFragmentTranslationAxisRayleigh_negative_supports_abs (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1, ∀ (c : ι → Spatial) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) →
      ∀ (u v : sobolevGraphClosure m.electrons), closedMass u = 1 →
      u ∈ closedFragmentGroundSpace m Y m.electrons → (closedMassPair m.electrons u v).re = 0 →
      ∀ (selected : ι × Fin 3) (κ : ℕ), κ ≤ 4 → ∀ β > 0, ∀ D ≥ 0,
      β / r ^ κ ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentTranslationCartesianAxis selected) u v) 0| →
      closedFragmentTranslationEnergyExpectation m Y r c 0 v -
        closedMass v * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D →
      (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c
        (t • fragmentTranslationCartesianAxis i) u) 0) ≤ (β / (D + 1)) * β / r ^ (2 * κ) →
      ∃ w : sobolevGraphClosure m.electrons, (w = v ∨ w = -v) ∧
      let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u w i
        (fragmentTranslationAxisRayleighMix selected i β D r κ)
      (∀ i : ι × Fin 3, F i 0 = groundEnergy m Y ∧ ContDiffOn ℝ 2 (F i)
          (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
          ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
            closedMass (fragmentTranslationAxisRayleighTrial u w (fragmentTranslationAxisRayleighMix selected i β D r κ) t) = 1 ∧
            ∃ Z : Configuration m,
              (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧ groundEnergy m Z ≤ F i t) ∧
        (∑ i, iteratedDeriv 2 (F i) 0) ≤ -((β / (D + 1)) * β / r ^ 8) := by
  obtain ⟨C, hC, hAll⟩ := exists_closedFragmentTranslationAxisRayleigh_negative_supports (ι := ι) m
  refine ⟨C, hC, fun r hr c Y ν hSep hCore u v hu hGround hOrth selected κ hκ β hβ D hD hSlope hDefect hTrace => ?_⟩
  obtain ⟨w, hw, hOrth', hMass, hJ, hs⟩ :=
    exists_oriented_closedFragmentTranslationAxisRayleigh_auxiliary m Y r (zero_lt_one.trans_le hr) c u v hOrth selected
  refine ⟨w, hw, hAll r hr c Y ν hSep hCore u w hu hGround hOrth' selected κ hκ β hβ D hD ?_ ?_ hTrace⟩
  · exact hSlope.trans_eq hs.symm
  · rwa [hJ, hMass]

end Isomerization
