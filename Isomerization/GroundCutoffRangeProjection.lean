import Isomerization.FullDecoupledAmbientInverse
import Isomerization.FullGroundCutoffLift
import Isomerization.FiniteCutoffProjection

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem finiteDimensional_fullProductAmbientGroundSpan (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    FiniteDimensional ℂ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) := by
  unfold fullProductAmbientGroundSpan ambientTensorSpan
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem fullProductAmbientGroundProjection_eq_starProjection (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    [(fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).HasOrthogonalProjection] :
    fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ =
      (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).starProjection := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonal projection onto the exact physical image of a finite-dimensional subspace under the cutoff. -/
def cutoffRangeProjection (K : Submodule ℂ H) [FiniteDimensional ℂ K] (M : H →L[ℂ] H) : H →L[ℂ] H := by
  let T := M.comp K.subtypeL
  let P := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ P := Module.Finite.range T.toLinearMap
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  exact P.starProjection

theorem cutoffRangeProjection_eq_starProjection (K : Submodule ℂ H) [FiniteDimensional ℂ K] (M : H →L[ℂ] H)
    [(LinearMap.range (M.comp K.subtypeL).toLinearMap).HasOrthogonalProjection] :
    cutoffRangeProjection K M = (LinearMap.range (M.comp K.subtypeL).toLinearMap).starProjection := rfl

private theorem norm_sub_starProjection_le_of_member (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (x y : H) (hy : y ∈ P) : ‖x - P.starProjection x‖ ≤ ‖x - y‖ := by
  rw [P.starProjection_minimal]
  have hBound : BddBelow (Set.range fun p : P => ‖x - p.val‖) :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ norm_nonneg _⟩
  exact ciInf_le hBound ⟨y, hy⟩

/-- The two one-sided distances arise from the same relative cutoff error. -/
theorem norm_starProjection_sub_cutoffRangeProjection_le [CompleteSpace H]
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] [K.HasOrthogonalProjection]
    (M : H →L[ℂ] H) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hclose : ∀ p : K, ‖M p.val - p.val‖ ≤ δ * ‖p‖) :
    ‖K.starProjection - cutoffRangeProjection K M‖ ≤ δ + δ / (1 - δ) := by
  let T := M.comp K.subtypeL
  let P := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ P := Module.Finite.range T.toLinearMap
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  have hP : cutoffRangeProjection K M = P.starProjection := rfl
  rw [hP]
  have hden : 0 < 1 - δ := sub_pos.mpr hδ₁
  refine norm_starProjection_sub_le_of_distance K P hδ₀ (div_nonneg hδ₀ hden.le) ?_ ?_
  · intro x hx
    let p : K := ⟨x, hx⟩
    exact (norm_sub_starProjection_le_of_member P x (M x) ⟨p, rfl⟩).trans
      (by simpa only [norm_sub_rev] using hclose p)
  · intro y hy
    let q : P := ⟨y, hy⟩
    obtain ⟨I, hI, hNorm⟩ := exists_fullGroundCutoffRangeInverse K T hδ₁ hclose
    let p := I q
    have hp : M p.val = y := hI q
    have hpNorm : ‖p‖ ≤ (1 - δ)⁻¹ * ‖y‖ :=
      (I.le_opNorm q).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg q))
    calc
      ‖y - K.starProjection y‖ ≤ ‖y - p.val‖ := norm_sub_starProjection_le_of_member K y p.val p.property
      _ ≤ δ * ‖p‖ := by rw [← hp]; exact hclose p
      _ ≤ δ * ((1 - δ)⁻¹ * ‖y‖) := mul_le_mul_of_nonneg_left hpNorm hδ₀
      _ = δ / (1 - δ) * ‖y‖ := by ring

end Isomerization
