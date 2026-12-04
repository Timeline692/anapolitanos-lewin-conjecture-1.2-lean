import Isomerization.ComplementResolventBound
import Mathlib.Analysis.InnerProductSpace.Adjoint

open ContinuousLinearMap
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {D H : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Solve a coercive form equation on the graph domain with a physical source. -/
def coerciveWeakSolution (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) : H →L[ℂ] D :=
  (coerciveFormInverse B hc hB).comp (adjoint J)

/-- Physical value of the solution of a coercive form equation. -/
def coercivePhysicalInverse (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) : H →L[ℂ] H :=
  J.comp (coerciveWeakSolution J B hc hB)

theorem coerciveWeakSolution_spec (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f : H) (v : D) : B v (coerciveWeakSolution J B hc hB f) = inner ℂ (J v) f :=
  (coerciveFormInverse_weak B hc hB hHerm (adjoint J f) v).trans (adjoint_inner_right J v f)

theorem coerciveWeakSolution_unique (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f : H) (u : D) (hu : ∀ v, B v u = inner ℂ (J v) f) :
    u = coerciveWeakSolution J B hc hB f := by
  let d := u - coerciveWeakSolution J B hc hB f
  have hd : B d d = 0 := by
    change B d (u - coerciveWeakSolution J B hc hB f) = 0
    rw [map_sub, hu d, coerciveWeakSolution_spec J B hc hB hHerm, sub_self]
  have h := hB d
  rw [hd, Complex.zero_re] at h
  by_contra hn
  have hp : 0 < c * ‖d‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2)
  exact (not_lt_of_ge h) hp

theorem coercivePhysicalInverse_inner (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f g : H) :
    inner ℂ (coercivePhysicalInverse J B hc hB f) g =
      inner ℂ f (coercivePhysicalInverse J B hc hB g) := by
  let u := coerciveWeakSolution J B hc hB f
  let v := coerciveWeakSolution J B hc hB g
  change inner ℂ (J u) g = inner ℂ f (J v)
  calc
    _ = B u v := (coerciveWeakSolution_spec J B hc hB hHerm g u).symm
    _ = conj (B v u) := (hHerm v u).symm
    _ = _ := by rw [coerciveWeakSolution_spec J B hc hB hHerm, inner_conj_symm]

theorem coercivePhysicalInverse_isSelfAdjoint (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ)
    {c : ℝ} (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re)
    (hHerm : ∀ u v, conj (B u v) = B v u) :
    IsSelfAdjoint (coercivePhysicalInverse J B hc hB) :=
  (show (coercivePhysicalInverse J B hc hB).toLinearMap.IsSymmetric from
    coercivePhysicalInverse_inner J B hc hB hHerm).isSelfAdjoint

theorem norm_coerciveWeakSolution_le (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) : ‖coerciveWeakSolution J B hc hB‖ ≤ ‖J‖ / c := by
  calc
    _ ≤ ‖coerciveFormInverse B hc hB‖ * ‖adjoint J‖ :=
      (coerciveFormInverse B hc hB).opNorm_comp_le _
    _ ≤ c⁻¹ * ‖J‖ := by
      rw [(adjoint (𝕜 := ℂ) (E := D) (F := H)).norm_map J]
      exact mul_le_mul_of_nonneg_right (norm_coerciveFormInverse_le B hc hB) (norm_nonneg J)
    _ = _ := by rw [div_eq_inv_mul]

theorem norm_coercivePhysicalInverse_le (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ}
    (hc : 0 < c) (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) :
    ‖coercivePhysicalInverse J B hc hB‖ ≤ ‖J‖ ^ 2 / c := by
  calc
    _ ≤ ‖J‖ * ‖coerciveWeakSolution J B hc hB‖ := J.opNorm_comp_le _
    _ ≤ ‖J‖ * (‖J‖ / c) := mul_le_mul_of_nonneg_left (norm_coerciveWeakSolution_le J B hc hB) (norm_nonneg J)
    _ = _ := by ring

variable (J : D →L[ℂ] H) (B₁ B₂ : D →L⋆[ℂ] D →L[ℂ] ℂ) {c₁ c₂ : ℝ}
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (h₁ : ∀ u, c₁ * ‖u‖ ^ 2 ≤ (B₁ u u).re) (h₂ : ∀ u, c₂ * ‖u‖ ^ 2 ≤ (B₂ u u).re)

theorem coercivePhysicalInverse_sub_eq :
    coercivePhysicalInverse J B₁ hc₁ h₁ - coercivePhysicalInverse J B₂ hc₂ h₂ =
      J.comp ((coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂).comp (adjoint J)) := by
  ext f : 1
  simp only [coercivePhysicalInverse, coerciveWeakSolution, comp_apply, sub_apply, map_sub]

/-- A perturbation in the form norm costs at most twice the embedding norm
as factors in the physical operator norm. -/
theorem norm_coercivePhysicalInverse_sub_le {δ : ℝ} (hδ : ‖B₂ - B₁‖ ≤ δ) :
    ‖coercivePhysicalInverse J B₁ hc₁ h₁ - coercivePhysicalInverse J B₂ hc₂ h₂‖ ≤
      ‖J‖ ^ 2 * δ / (c₁ * c₂) := by
  let G := coerciveFormInverse B₁ hc₁ h₁ - coerciveFormInverse B₂ hc₂ h₂
  have hG : ‖G‖ ≤ δ / (c₁ * c₂) :=
    (norm_coerciveFormInverse_sub_le B₁ B₂ hc₁ hc₂ h₁ h₂).trans
      (div_le_div_of_nonneg_right hδ (mul_nonneg hc₁.le hc₂.le))
  rw [coercivePhysicalInverse_sub_eq]
  change ‖J.comp (G.comp (adjoint J))‖ ≤ _
  calc
    _ ≤ ‖J‖ * ‖G.comp (adjoint J)‖ := J.opNorm_comp_le _
    _ ≤ ‖J‖ * (‖G‖ * ‖adjoint J‖) := mul_le_mul_of_nonneg_left (G.opNorm_comp_le _) (norm_nonneg J)
    _ ≤ ‖J‖ * (δ / (c₁ * c₂) * ‖J‖) := by
      rw [(adjoint (𝕜 := ℂ) (E := D) (F := H)).norm_map J]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (norm_nonneg J)) (norm_nonneg J)
    _ = _ := by ring

theorem norm_coercivePhysicalInverse_sub_le_of_form_bound {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ u v, ‖B₂ u v - B₁ u v‖ ≤ δ * ‖u‖ * ‖v‖) :
    ‖coercivePhysicalInverse J B₁ hc₁ h₁ - coercivePhysicalInverse J B₂ hc₂ h₂‖ ≤
      ‖J‖ ^ 2 * δ / (c₁ * c₂) := by
  apply norm_coercivePhysicalInverse_sub_le J B₁ B₂ hc₁ hc₂ h₁ h₂
  apply (B₂ - B₁).opNorm_le_bound₂ hδ
  intro u v
  simpa only [ContinuousLinearMap.sub_apply] using hclose u v

end Isomerization
