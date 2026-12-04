import Isomerization.ComplexLaxMilgram
import Isomerization.Spectral

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Inverse of the Riesz operator of a bounded coercive form on its Hilbert form domain. -/
def coerciveFormInverse (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) : E →L[ℂ] E :=
  (complexLaxMilgramEquiv B hc hB).symm.toContinuousLinearMap

theorem coerciveFormInverse_weak (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f v : E) : B v (coerciveFormInverse B hc hB f) = inner ℂ v f :=
  complexLaxMilgramEquiv_symm_apply B hc hB hHerm f v

theorem norm_coerciveFormInverse_le (B : E →L⋆[ℂ] E →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re) : ‖coerciveFormInverse B hc hB‖ ≤ c⁻¹ := by
  apply (coerciveFormInverse B hc hB).opNorm_le_bound (inv_nonneg.mpr hc.le)
  intro f
  change ‖(complexLaxMilgramEquiv B hc hB).symm f‖ ≤ c⁻¹ * ‖f‖
  calc
    _ = c⁻¹ * (c * ‖(complexLaxMilgramEquiv B hc hB).symm f‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (complexLaxMilgramEquiv_symm_bound B hc hB f)
      (inv_nonneg.mpr hc.le)

private theorem continuousLinearMapOfBilin_sub (B₁ B₂ : E →L⋆[ℂ] E →L[ℂ] ℂ) :
    continuousLinearMapOfBilin (B₂ - B₁) =
      continuousLinearMapOfBilin B₂ - continuousLinearMapOfBilin B₁ := by
  ext x : 1
  change (toDual ℂ E).symm (B₂ x - B₁ x) =
    (toDual ℂ E).symm (B₂ x) - (toDual ℂ E).symm (B₁ x)
  exact map_sub _ _ _

private theorem norm_continuousLinearMapOfBilin_le (B : E →L⋆[ℂ] E →L[ℂ] ℂ) :
    ‖continuousLinearMapOfBilin B‖ ≤ ‖B‖ := by
  apply (continuousLinearMapOfBilin B).opNorm_le_bound (norm_nonneg B)
  intro x
  change ‖(toDual ℂ E).symm (B x)‖ ≤ ‖B‖ * ‖x‖
  rw [(toDual ℂ E).symm.norm_map]
  exact B.le_opNorm x

variable (B₁ B₂ : E →L⋆[ℂ] E →L[ℂ] ℂ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (h₁ : ∀ v, c₁ * ‖v‖ ^ 2 ≤ (B₁ v v).re) (h₂ : ∀ v, c₂ * ‖v‖ ^ 2 ≤ (B₂ v v).re)

/-- The second resolvent identity on the common form domain. -/
theorem coerciveFormInverse_sub_eq :
    coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂ =
      (coerciveFormInverse B₁ hc₁ h₁).comp
        ((continuousLinearMapOfBilin (B₂ - B₁)).comp (coerciveFormInverse B₂ hc₂ h₂)) := by
  let T₁ := complexLaxMilgramEquiv B₁ hc₁ h₁
  let T₂ := complexLaxMilgramEquiv B₂ hc₂ h₂
  ext f : 1
  rw [continuousLinearMapOfBilin_sub]
  change T₁.symm f - T₂.symm f = T₁.symm (T₂ (T₂.symm f) - T₁ (T₂.symm f))
  rw [map_sub, T₂.apply_symm_apply, T₁.symm_apply_apply]

/-- The inverse depends on the form with the product of the two coercivity
constants in the denominator. -/
theorem norm_coerciveFormInverse_sub_le :
    ‖coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂‖ ≤ ‖B₂ - B₁‖ / (c₁ * c₂) := by
  let G₁ := coerciveFormInverse B₁ hc₁ h₁
  let G₂ := coerciveFormInverse B₂ hc₂ h₂
  let D := continuousLinearMapOfBilin (B₂ - B₁)
  rw [coerciveFormInverse_sub_eq]
  change ‖G₁.comp (D.comp G₂)‖ ≤ _
  calc
    _ ≤ ‖G₁‖ * ‖D.comp G₂‖ := G₁.opNorm_comp_le _
    _ ≤ ‖G₁‖ * (‖D‖ * ‖G₂‖) := mul_le_mul_of_nonneg_left (D.opNorm_comp_le _) (norm_nonneg _)
    _ ≤ c₁⁻¹ * (‖B₂ - B₁‖ * c₂⁻¹) :=
      mul_le_mul (norm_coerciveFormInverse_le B₁ hc₁ h₁)
        (mul_le_mul (norm_continuousLinearMapOfBilin_le _) (norm_coerciveFormInverse_le B₂ hc₂ h₂)
          (norm_nonneg G₂) (norm_nonneg (B₂ - B₁))) (by positivity) (inv_nonneg.mpr hc₁.le)
    _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring

theorem norm_coerciveFormInverse_sub_le_of_form_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ u v, ‖B₂ u v - B₁ u v‖ ≤ δ * ‖u‖ * ‖v‖) :
    ‖coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂‖ ≤ δ / (c₁ * c₂) := by
  refine (norm_coerciveFormInverse_sub_le B₁ B₂ hc₁ hc₂ h₁ h₂).trans
    (div_le_div_of_nonneg_right ?_ (mul_nonneg hc₁.le hc₂.le))
  apply (B₂ - B₁).opNorm_le_bound₂ hδ
  intro u v
  simpa only [ContinuousLinearMap.sub_apply] using hclose u v

/-- The inverse comparison for a pair of dipole sources on the common form domain. -/
theorem norm_inner_coerciveFormInverse_sub_le {δ : ℝ} (hδ : ‖B₂ - B₁‖ ≤ δ) (u v : E) :
    ‖inner ℂ u (coerciveFormInverse B₁ hc₁ h₁ v) -
        inner ℂ u (coerciveFormInverse B₂ hc₂ h₂ v)‖ ≤
      δ / (c₁ * c₂) * (‖u‖ * ‖v‖) := by
  let G := coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂
  have hG : ‖G‖ ≤ δ / (c₁ * c₂) :=
    (norm_coerciveFormInverse_sub_le B₁ B₂ hc₁ hc₂ h₁ h₂).trans
      (div_le_div_of_nonneg_right hδ (mul_nonneg hc₁.le hc₂.le))
  rw [← inner_sub_right]
  change ‖inner ℂ u (G v)‖ ≤ _
  calc
    _ ≤ ‖u‖ * ‖G v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (δ / (c₁ * c₂) * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((G.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- An inverse error of order one and two source norms of order three give
an error of order seven in the resolvent pairing. -/
theorem norm_inner_coerciveFormInverse_sub_le_of_dipole_scale {R M U V : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (u v : E)
    (hδ : ‖B₂ - B₁‖ ≤ M / R) (hu : ‖u‖ ≤ U / R ^ 3) (hv : ‖v‖ ≤ V / R ^ 3) :
    ‖inner ℂ u (coerciveFormInverse B₁ hc₁ h₁ v) -
        inner ℂ u (coerciveFormInverse B₂ hc₂ h₂ v)‖ ≤
      (M * U * V) / (c₁ * c₂ * R ^ 7) := by
  calc
    _ ≤ (M / R) / (c₁ * c₂) * (‖u‖ * ‖v‖) :=
      norm_inner_coerciveFormInverse_sub_le B₁ B₂ hc₁ hc₂ h₁ h₂ hδ u v
    _ ≤ (M / R) / (c₁ * c₂) * ((U / R ^ 3) * (V / R ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hu hv (norm_nonneg v) ((norm_nonneg u).trans hu))
        (by positivity)
    _ = _ := by field_simp

omit [CompleteSpace E] in
/-- A positive mass gap and a kinetic lower bound yield a coercive form on
the complementary Hilbert form domain. -/
theorem coerciveForm_of_gap_kinetic (B : E →L⋆[ℂ] E →L[ℂ] ℂ)
    (mass kinetic : E → ℝ) {g κ C : ℝ} (hg : 0 < g) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hmass : ∀ x, 0 ≤ mass x) (hkinetic : ∀ x, 0 ≤ kinetic x)
    (hgap : ∀ x, g * mass x ≤ (B x x).re)
    (hform : ∀ x, κ * kinetic x - C * mass x ≤ (B x x).re)
    (hnorm : ∀ x, ‖x‖ ^ 2 ≤ mass x + kinetic x) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ (B v v).re := by
  obtain ⟨c, hc, h⟩ := Spectral.coercive_of_gap_kinetic mass kinetic
    (fun x => (B x x).re) hg hκ hC hmass hkinetic hgap hform
  exact ⟨c, hc, fun v => (mul_le_mul_of_nonneg_left (hnorm v) hc.le).trans (h v)⟩

end Isomerization
