import Isomerization.FragmentTranslationAxisRayleighCurvature
import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A negative sum of contacting Cartesian upper-line curvatures yields
one physical unit displacement upper line with the averaged curvature. -/
theorem exists_unit_fragmentTranslation_support_of_axis_sum (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → ι) {r C γ : ℝ} (hr : 0 < r) (hC : 0 < C)
    (F : (ι × Fin 3) → ℝ → ℝ)
    (hF : ∀ i, F i 0 = groundEnergy m Y ∧
      ContDiffOn ℝ 2 (F i) (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
      ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
      ∃ Z : Configuration m,
        (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧
          groundEnergy m Z ≤ F i t)
    (hSum : (∑ i, iteratedDeriv 2 (F i) 0) ≤ -(γ / r ^ 8)) :
    ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧
      ContDiffAt ℝ 2 g 0 ∧ g 0 = groundEnergy m Y ∧
        iteratedDeriv 2 g 0 ≤ -((γ / (Fintype.card (ι × Fin 3) : ℝ)) / r ^ 8) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m, groundEnergy m Z ≤ g t ∧
        ∀ j, Z.val j = Y.val j + fragmentBlockDisplacement (t • v) (ν j) := by
  classical
  let M := (Fintype.card (ι × Fin 3) : ℝ)
  let avg := -(γ / M / r ^ 8)
  have hM : M ≠ 0 := by
    dsimp only [M]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ι × Fin 3) ≠ 0)
  have hAvg : (∑ _ : ι × Fin 3, avg) = -(γ / r ^ 8) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change M * -(γ / M / r ^ 8) = _
    rw [div_right_comm γ M, mul_neg, mul_comm M, div_mul_cancel₀ _ hM]
  have hBound : (∑ i, iteratedDeriv 2 (F i) 0) ≤ ∑ _ : ι × Fin 3, avg :=
    hAvg.symm ▸ hSum
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hBound
  let v := EuclideanSpace.basisFun (ι × Fin 3) ℝ i
  let U := fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)
  have hZero : (0 : ℝ) ∈ U := by
    simp only [U, fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero,
      Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hU : U ∈ 𝓝 (0 : ℝ) :=
    (isOpen_fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)).mem_nhds hZero
  refine ⟨v, F i, (EuclideanSpace.basisFun (ι × Fin 3) ℝ).norm_eq_one i,
    (hF i).2.1.contDiffAt hU, (hF i).1, hi, ?_⟩
  filter_upwards [hU] with t ht
  obtain ⟨Z, hZ, hEnergy⟩ := (hF i).2.2 t ht
  refine ⟨Z, hEnergy, fun j => ?_⟩
  simpa only [v, ← fragmentTranslationCartesianAxis_smul] using hZ j

end Isomerization
