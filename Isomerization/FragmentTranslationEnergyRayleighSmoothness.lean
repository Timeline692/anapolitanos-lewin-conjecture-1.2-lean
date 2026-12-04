import Isomerization.FragmentTranslationEnergyRayleigh
import Isomerization.FragmentTranslationEnergyHessianTail

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem contDiffOn_closedFragmentTranslationEnergyPolarization_of_expectation (m : Molecule)
    (Y : Configuration m) (r : ℝ) (c y h : ι → Spatial) {U : Set ℝ}
    (hJ : ∀ u : sobolevGraphClosure m.electrons,
      ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) u) U)
    (u v : sobolevGraphClosure m.electrons) :
    ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (y + t • h) u v) U :=
  ((hJ (u + v)).sub (hJ (u - v))).div_const 4

/-- The actual off-diagonal real energy coefficient is (C^2) along a
small affine fragment displacement. -/
theorem exists_contDiffOn_closedFragmentTranslationEnergyPolarization_affineLine (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (Y : Configuration m)
      (u v : sobolevGraphClosure m.electrons),
      ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (y + t • h) u v)
        (fragmentTranslationAffineLineDomain r C y h) := by
  obtain ⟨C, hC, hJ⟩ := exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  exact ⟨C, hC, fun r hr c y h Y u v =>
    contDiffOn_closedFragmentTranslationEnergyPolarization_of_expectation m Y r c y h (hJ r hr c y h Y) u v⟩

/-- A normalized Rayleigh perturbation remains (C^2) along a small
affine displacement when the real mixing amplitude is (C^2). -/
theorem exists_contDiffOn_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (Y : Configuration m)
      (u v : sobolevGraphClosure m.electrons),
      closedMass u = 1 → (closedMassPair m.electrons u v).re = 0 →
      ∀ amplitude : ℝ → ℝ, ContDiffOn ℝ 2 amplitude (fragmentTranslationAffineLineDomain r C y h) →
      ContDiffOn ℝ 2 (fun t : ℝ =>
        let N := 1 + (amplitude t) ^ 2 * closedMass v
        let w := (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • (u + (amplitude t : ℂ) • v)
        closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) w)
        (fragmentTranslationAffineLineDomain r C y h) := by
  obtain ⟨C₁, hC₁, hLine⟩ := exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  obtain ⟨C₂, hC₂, hRayleigh⟩ := exists_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y h Y u v hu hOrth amplitude hAmp => ?_⟩
  let U := fragmentTranslationAffineLineDomain r C y h
  let J (w : sobolevGraphClosure m.electrons) (t : ℝ) :=
    closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) w
  let P (t : ℝ) := closedFragmentTranslationEnergyPolarization m Y r c (y + t • h) u v
  let N (t : ℝ) := 1 + (amplitude t) ^ 2 * closedMass v
  have hSub (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : U ⊆ fragmentTranslationAffineLineDomain r D y h :=
    fun _ ht => ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hJ (w : sobolevGraphClosure m.electrons) : ContDiffOn ℝ 2 (J w) U :=
    (hLine r hr c y h Y w).mono (hSub C₁ hC₁ (le_max_left _ _))
  have hP : ContDiffOn ℝ 2 P U :=
    contDiffOn_closedFragmentTranslationEnergyPolarization_of_expectation m Y r c y h hJ u v
  have hN : ContDiffOn ℝ 2 N U := contDiffOn_const.add ((hAmp.pow 2).mul contDiffOn_const)
  have hMass : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hNpos (t : ℝ) : 0 < N t := by dsimp only [N]; positivity
  have hNum : ContDiffOn ℝ 2 (fun t => J u t + 2 * amplitude t * P t + amplitude t ^ 2 * J v t) U :=
    ((hJ u).add ((contDiffOn_const.mul hAmp).mul hP)).add ((hAmp.pow 2).mul (hJ v))
  refine (hNum.div hN fun t _ => (hNpos t).ne').congr ?_
  intro t ht
  have hSmall : (∑ a, ‖(y + t • h) a‖) ≤ r / (2 * C₂) :=
    (show (∑ a, ‖(y + t • h) a‖) < r / (2 * C₂) from hSub C₂ hC₂ (le_max_right _ _) ht).le
  exact (hRayleigh r hr c (y + t • h) hSmall m Y u v hu hOrth (amplitude t)).2.1

end Isomerization
