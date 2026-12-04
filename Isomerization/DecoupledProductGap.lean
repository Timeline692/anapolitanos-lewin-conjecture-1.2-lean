import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Isomerization.ProductL2Coefficients

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If the sequential projection vanishes, the two projection defects
dominate the squared norm of the vector. -/
theorem norm_sq_le_sum_projection_defects_sq (P Q : Submodule ℂ H)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] (u : H)
    (hu : P.starProjection (Q.starProjection u) = 0) :
    ‖u‖ ^ 2 ≤ ‖u - P.starProjection u‖ ^ 2 + ‖u - Q.starProjection u‖ ^ 2 := by
  have hsplit : ‖u‖ ^ 2 = ‖u - P.starProjection u‖ ^ 2 + ‖P.starProjection u‖ ^ 2 := by
    simpa only [pow_two, Submodule.starProjection_apply] using P.orthogonalProjectionFn_norm_sq u
  have hproj : ‖P.starProjection u‖ ≤ ‖u - Q.starProjection u‖ := by
    have h := P.norm_starProjection_apply_le (u - Q.starProjection u)
    rwa [map_sub, hu, sub_zero] at h
  rw [hsplit]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hproj 2) _

/-- Two commuting fragment projections give a gap on the complement of
their common ground space, with constant the smaller fragment gap. -/
theorem decoupled_excess_ge_min_gap_of_commuting_projections (P Q : Submodule ℂ H)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hcomm : ∀ v, P.starProjection (Q.starProjection v) = Q.starProjection (P.starProjection v))
    {u : H} (hu : u ∈ (P ⊓ Q)ᗮ) {g₁ g₂ E₁ E₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : g₁ * ‖u - P.starProjection u‖ ^ 2 ≤ E₁)
    (h₂ : g₂ * ‖u - Q.starProjection u‖ ^ 2 ≤ E₂) :
    min g₁ g₂ * ‖u‖ ^ 2 ≤ E₁ + E₂ := by
  let w := P.starProjection (Q.starProjection u)
  have hwP : w ∈ P := P.starProjection_apply_mem _
  have hwQ : w ∈ Q := by
    change P.starProjection (Q.starProjection u) ∈ Q
    rw [hcomm]
    exact Q.starProjection_apply_mem _
  have hz : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change ⟪w, P.starProjection (Q.starProjection u)⟫_ℂ = 0
    rw [← P.inner_starProjection_left_eq_right, P.starProjection_eq_self_iff.mpr hwP,
      ← Q.inner_starProjection_left_eq_right, Q.starProjection_eq_self_iff.mpr hwQ]
    exact hu w ⟨hwP, hwQ⟩
  calc
    _ ≤ min g₁ g₂ * (‖u - P.starProjection u‖ ^ 2 + ‖u - Q.starProjection u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (norm_sq_le_sum_projection_defects_sq P Q u hz) (le_min hg₁ hg₂)
    _ = min g₁ g₂ * ‖u - P.starProjection u‖ ^ 2 + min g₁ g₂ * ‖u - Q.starProjection u‖ ^ 2 :=
      mul_add _ _ _
    _ ≤ g₁ * ‖u - P.starProjection u‖ ^ 2 + g₂ * ‖u - Q.starProjection u‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    _ ≤ _ := add_le_add h₁ h₂

/-- For finite orthonormal ground-state bases, the product-space complement
inherits the smaller of the two gaps on the partial projection defects. -/
theorem l2Product_excess_ge_min_gap_of_partialCoefficients {X Y ι κ : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [Fintype κ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν) (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (z : Lp ℂ 2 (μ.prod ν)) (horth : ∀ i j, ⟪l2ProductTensor (a i) (b j), z⟫_ℂ = 0)
    {g₁ g₂ E₁ E₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : g₁ * (‖z‖ ^ 2 - ∑ i, ‖(l2ProductTensorLeft (a i)).adjoint z‖ ^ 2) ≤ E₁)
    (h₂ : g₂ * (‖z‖ ^ 2 - ∑ j, ‖(l2ProductTensorRight (b j)).adjoint z‖ ^ 2) ≤ E₂) :
    min g₁ g₂ * ‖z‖ ^ 2 ≤ E₁ + E₂ := by
  let A : ℝ := ∑ i, ‖(l2ProductTensorLeft (a i)).adjoint z‖ ^ 2
  let B : ℝ := ∑ j, ‖(l2ProductTensorRight (b j)).adjoint z‖ ^ 2
  have hAB : A + B ≤ ‖z‖ ^ 2 := l2Product_partialCoefficient_mass_sum_le a b ha hb z horth
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdA : 0 ≤ ‖z‖ ^ 2 - A := by linarith only [hAB, hB]
  have hdB : 0 ≤ ‖z‖ ^ 2 - B := by linarith only [hAB, hA]
  have hd : ‖z‖ ^ 2 ≤ (‖z‖ ^ 2 - A) + (‖z‖ ^ 2 - B) := by linarith only [hAB]
  calc
    _ ≤ min g₁ g₂ * ((‖z‖ ^ 2 - A) + (‖z‖ ^ 2 - B)) := mul_le_mul_of_nonneg_left hd (le_min hg₁ hg₂)
    _ = min g₁ g₂ * (‖z‖ ^ 2 - A) + min g₁ g₂ * (‖z‖ ^ 2 - B) := mul_add _ _ _
    _ ≤ g₁ * (‖z‖ ^ 2 - A) + g₂ * (‖z‖ ^ 2 - B) :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hdA)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hdB)
    _ ≤ _ := add_le_add h₁ h₂

end Isomerization
