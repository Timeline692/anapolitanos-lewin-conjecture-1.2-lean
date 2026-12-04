import Isomerization.FragmentTranslationCoreInverse
import Isomerization.FragmentTranslationReverseGraphBound
import Isomerization.FragmentTranslationSobolevTransport

open Function
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

set_option maxHeartbeats 900000 in
/-- The Jacobian-weighted pullback of a fragment translation is a continuous
linear equivalence of the fermionic form domains. -/
theorem exists_fragmentTranslationFormEquiv (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hInvSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hInvLip : LipschitzWith 2 H.symm)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z) :
    ∃ L : sobolevGraphClosure n ≃L[ℂ] sobolevGraphClosure n,
      (∀ u, formEmbedding n (L u) =
        fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding n u)) ∧
      ∀ ψ, L (formCoreToClosure n ψ) =
        formCoreToClosure n (fragmentTranslationFormCore r c y H hH hJ ψ) := by
  obtain ⟨C, hC, hPoint⟩ := exists_fragmentTranslationSpinorPullback_derivative_sq_bound r hr c y hJ
  have hBound := fragmentTranslationFormCore_norm_le_of_pointwise (n := n) r c y H hH hF hJ hC
    (by
      intro ψ s x i j
      have hDiff : DifferentiableAt ℝ (ψ.val s) (fragmentTranslationPositions r c y x) :=
        (ψ.property.2 s).1.differentiable (by simp) _
      simpa only [mul_assoc] using hPoint ψ.val s x i j hDiff)
  have hInv (z : Spatial) : ‖((A z).symm : Spatial →L[ℝ] Spatial)‖ ≤ (2 : ℝ) := by
    simpa only [NNReal.coe_ofNat] using
      norm_inverse_fragmentTranslationDifferential_le r c y H hH hInvSmooth hInvLip A hA z
  obtain ⟨D, hD, hLower⟩ := exists_fragmentTranslationFormCore_reverse_norm_bound (n := n)
    r hr c y H hH hF hJ A hA (by norm_num : (0 : ℝ) ≤ 2) hInv
  exact exists_formDomainEquiv_of_core_bounds (fragmentTranslationFormCore r c y H hH hJ)
    (fragmentTranslationFormCore_surjective r c y H hH hInvSmooth hJ)
    (fragmentTranslationFermionIsometry r c y hF hJ).toContinuousLinearMap
    (by positivity) hD.le (fragmentTranslationFormCore_L2 r c y H hH hF hJ) hBound hLower

set_option maxHeartbeats 700000 in
/-- The concrete small-displacement condition gives invertible transport
of the full Coulomb form domain for every electron number. -/
theorem exists_small_fragmentTranslationFormEquiv :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ c y : ι → Spatial, (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∃ (hF : Bijective (fragmentTranslationMap r c y))
        (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z),
        ∀ n : ℕ, ∃ L : sobolevGraphClosure n ≃L[ℂ] sobolevGraphClosure n,
          ∀ u, formEmbedding n (L u) =
            fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding n u) := by
  obtain ⟨C₁, hC₁, hDiff⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy => ?_⟩
  have hSmall₁ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₁)
    (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  have hSmall₂ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₂)
    (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  obtain ⟨H, hH, _, hInvSmooth, _, hInvLip, hDiffEq⟩ := hDiff r hr c y hSmall₁
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hJ := hDet r hr c y hSmall₂
  choose A hA using hDiffEq
  have hA' : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z := by
    simpa only [hH] using hA
  refine ⟨hF, hJ, fun n => ?_⟩
  obtain ⟨L, hValues, _⟩ := exists_fragmentTranslationFormEquiv (n := n)
    r hr c y H hH hInvSmooth hInvLip hF hJ A hA'
  exact ⟨L, hValues⟩

end Isomerization
