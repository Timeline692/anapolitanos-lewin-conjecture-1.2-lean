import Isomerization.PhysicalMassResolvent

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The physical second-resolvent norm estimate follows directly from a
physical bound on the form difference on the common graph domain. -/
theorem norm_physicalWeakInverse_sub_le_of_mass_formBound (J : D →L[ℂ] H)
    (B B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ) (U U₀ : H →L[ℂ] D)
    {γ g δ : ℝ} (hγ : 0 < γ) (hg : 0 < g) (hδ : 0 ≤ δ)
    (hGap : ∀ u, γ * ‖J u‖ ^ 2 ≤ (B u u).re)
    (hGap₀ : ∀ u, g * ‖J u‖ ^ 2 ≤ (B₀ u u).re)
    (hSolve : ∀ f v, B v (U f) = inner ℂ (J v) f)
    (hSolve₀ : ∀ f v, B₀ v (U₀ f) = inner ℂ (J v) f)
    (hDiff : ∀ v u, ‖B v u - B₀ v u‖ ≤ δ * ‖J v‖ * ‖J u‖) :
    ‖J.comp U - J.comp U₀‖ ≤ δ / (γ * g) := by
  have hInv₀ := norm_physicalWeakInverse_le_of_massGap J B₀ U₀ hg hGap₀ hSolve₀
  apply (J.comp U - J.comp U₀).opNorm_le_bound (div_nonneg hδ (mul_pos hγ hg).le)
  intro t
  let w := U t - U₀ t
  have hApp : (J.comp U - J.comp U₀) t = J w := by
    simp only [w, map_sub, sub_apply, comp_apply]
  rw [hApp]
  have hdiag : B w w = -(B w (U₀ t) - B₀ w (U₀ t)) := by
    dsimp only [w] at ⊢
    rw [map_sub, hSolve, ← hSolve₀]
    ring
  have hbound : γ * ‖J w‖ ^ 2 ≤ δ * ‖J w‖ * ‖J (U₀ t)‖ := calc
    _ ≤ (B w w).re := hGap w
    _ ≤ ‖B w w‖ := Complex.re_le_norm _
    _ = ‖B w (U₀ t) - B₀ w (U₀ t)‖ := by rw [hdiag, norm_neg]
    _ ≤ _ := hDiff w (U₀ t)
  by_cases hw : ‖J w‖ = 0
  · rw [hw]
    exact mul_nonneg (div_nonneg hδ (mul_pos hγ hg).le) (norm_nonneg _)
  have hwpos : 0 < ‖J w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
  have hcancel : γ * ‖J w‖ ≤ δ * ‖J (U₀ t)‖ := by
    apply (mul_le_mul_iff_right₀ hwpos).mp
    convert hbound using 1 <;> ring
  have h₀ : ‖J (U₀ t)‖ ≤ g⁻¹ * ‖t‖ :=
    ((J.comp U₀).le_opNorm t).trans (mul_le_mul_of_nonneg_right hInv₀ (norm_nonneg _))
  calc
    ‖J w‖ ≤ (δ * (g⁻¹ * ‖t‖)) / γ := by
      apply (le_div_iff₀ hγ).mpr
      rw [mul_comm (‖J w‖) γ]
      exact hcancel.trans (mul_le_mul_of_nonneg_left h₀ hδ)
    _ = δ / (γ * g) * ‖t‖ := by simp only [div_eq_mul_inv, mul_inv]; ring

end Isomerization
