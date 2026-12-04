import Isomerization.FragmentTranslationEnergyPolarization

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Subtracting a real multiple of the diagonal jet subtracts the same
multiple of the actual diagonal energy from the real mixed entry. -/
theorem exists_closedFragmentTranslationEnergyPolarization_centering :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u v : sobolevGraphClosure m.electrons) (μ : ℝ),
      closedFragmentTranslationEnergyPolarization m Y r c y u (v - (μ : ℂ) • u) =
        closedFragmentTranslationEnergyPolarization m Y r c y u v -
          μ * closedFragmentTranslationEnergyExpectation m Y r c y u := by
  obtain ⟨C, hC, hQ⟩ := exists_closedFragmentTranslationEnergyExpectation_real_quadratic (ι := ι)
  refine ⟨C, hC, fun r hr c y hy m Y u v μ => ?_⟩
  let J := closedFragmentTranslationEnergyExpectation m Y r c y
  let P := closedFragmentTranslationEnergyPolarization m Y r c y u v
  have hQuadratic (a b : ℝ) : J ((a : ℂ) • u + (b : ℂ) • v) =
      a ^ 2 * J u + 2 * a * b * P + b ^ 2 * J v := hQ r hr c y hy m Y u v a b
  have hPlus : u + (v - (μ : ℂ) • u) = (((1 - μ : ℝ) : ℂ) • u) + (((1 : ℝ) : ℂ) • v) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hMinus : u - (v - (μ : ℂ) • u) = (((1 + μ : ℝ) : ℂ) • u) + (((-1 : ℝ) : ℂ) • v) := by
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, add_smul, neg_smul, one_smul]
    abel
  change (J (u + (v - (μ : ℂ) • u)) - J (u - (v - (μ : ℂ) • u))) / 4 = P - μ * J u
  rw [hPlus, hMinus, hQuadratic, hQuadratic]
  ring

end Isomerization
