import Isomerization.PhysicalFormInverse

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A positive mass gap bounds the inverse on the physical Hilbert space. -/
theorem norm_physicalWeakInverse_le_of_massGap (J : D →L[ℂ] H)
    (B : D →L⋆[ℂ] D →L[ℂ] ℂ) (U : H →L[ℂ] D) {g : ℝ} (hg : 0 < g)
    (hGap : ∀ u, g * ‖J u‖ ^ 2 ≤ (B u u).re)
    (hSolve : ∀ f v, B v (U f) = inner ℂ (J v) f) :
    ‖J.comp U‖ ≤ g⁻¹ := by
  apply (J.comp U).opNorm_le_bound (inv_nonneg.mpr hg.le)
  intro f
  let x := J (U f)
  change ‖x‖ ≤ g⁻¹ * ‖f‖
  have hDiag := hGap (U f)
  rw [hSolve f (U f)] at hDiag
  have hMul : g * ‖x‖ ^ 2 ≤ ‖x‖ * ‖f‖ :=
    hDiag.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact mul_nonneg (inv_nonneg.mpr hg.le) (norm_nonneg _)
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  rw [← div_eq_inv_mul, le_div_iff₀ hg]
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [hMul]

/-- Two weak inverses on the same graph domain obey the physical second
resolvent identity when the form difference is a bounded physical operator. -/
theorem physicalWeakInverse_sub_eq_of_mass_formDifference (J : D →L[ℂ] H)
    (B B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ) (U U₀ : H →L[ℂ] D) (W : H →L[ℂ] H)
    {γ : ℝ} (hγ : 0 < γ) (hGap : ∀ u, γ * ‖J u‖ ^ 2 ≤ (B u u).re)
    (hSolve : ∀ f v, B v (U f) = inner ℂ (J v) f)
    (hSolve₀ : ∀ f v, B₀ v (U₀ f) = inner ℂ (J v) f)
    (hDiff : ∀ v u, B v u - B₀ v u = inner ℂ (J v) (W (J u))) :
    J.comp U - J.comp U₀ = -(J.comp U).comp (W.comp (J.comp U₀)) := by
  ext f : 1
  let d := U f - U₀ f + U (W (J (U₀ f)))
  have hd (v : D) : B v d = 0 := by
    dsimp only [d]
    rw [map_add, map_sub, hSolve f v, hSolve (W (J (U₀ f))) v,
      ← hDiff v (U₀ f), hSolve₀ f v]
    abel
  have hzero : J d = 0 := by
    by_contra hne
    have h := hGap d
    rw [hd d, Complex.zero_re] at h
    exact (not_lt_of_ge h) (mul_pos hγ (pow_pos (norm_pos_iff.mpr hne) 2))
  have hz : J (U f) - J (U₀ f) + J (U (W (J (U₀ f)))) = 0 := by
    simpa only [d, map_add, map_sub] using hzero
  change J (U f) - J (U₀ f) = -J (U (W (J (U₀ f))))
  exact eq_neg_of_add_eq_zero_left hz

/-- The two physical mass gaps control the physical inverse difference. -/
theorem norm_physicalWeakInverse_sub_le_of_mass_formDifference (J : D →L[ℂ] H)
    (B B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ) (U U₀ : H →L[ℂ] D) (W : H →L[ℂ] H)
    {γ g δ : ℝ} (hγ : 0 < γ) (hg : 0 < g) (hδ : ‖W‖ ≤ δ)
    (hGap : ∀ u, γ * ‖J u‖ ^ 2 ≤ (B u u).re)
    (hGap₀ : ∀ u, g * ‖J u‖ ^ 2 ≤ (B₀ u u).re)
    (hSolve : ∀ f v, B v (U f) = inner ℂ (J v) f)
    (hSolve₀ : ∀ f v, B₀ v (U₀ f) = inner ℂ (J v) f)
    (hDiff : ∀ v u, B v u - B₀ v u = inner ℂ (J v) (W (J u))) :
    ‖J.comp U - J.comp U₀‖ ≤ δ / (γ * g) := by
  rw [physicalWeakInverse_sub_eq_of_mass_formDifference J B B₀ U U₀ W hγ hGap hSolve hSolve₀ hDiff]
  let R := J.comp U
  let R₀ := J.comp U₀
  change ‖-R.comp (W.comp R₀)‖ ≤ _
  rw [norm_neg]
  have hR : ‖R‖ ≤ γ⁻¹ := norm_physicalWeakInverse_le_of_massGap J B U hγ hGap hSolve
  have hR₀ : ‖R₀‖ ≤ g⁻¹ := norm_physicalWeakInverse_le_of_massGap J B₀ U₀ hg hGap₀ hSolve₀
  calc
    _ ≤ ‖R‖ * ‖W.comp R₀‖ := R.opNorm_comp_le _
    _ ≤ ‖R‖ * (‖W‖ * ‖R₀‖) :=
      mul_le_mul_of_nonneg_left (W.opNorm_comp_le _) (norm_nonneg R)
    _ ≤ γ⁻¹ * (δ * g⁻¹) :=
      mul_le_mul hR (mul_le_mul hδ hR₀ (norm_nonneg _) ((norm_nonneg W).trans hδ))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hγ.le)
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

end Isomerization
