import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.NormedSpace

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The inverse of a cutoff map on its physical range, controlled by the
distance from the original ground-subspace inclusion. -/
theorem exists_fullGroundCutoffRangeInverse (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (T : K →L[ℂ] H) {δ : ℝ} (hδ₁ : δ < 1)
    (hclose : ∀ p : K, ‖T p - p.val‖ ≤ δ * ‖p‖) :
    let P := LinearMap.range T.toLinearMap
    ∃ I : P →L[ℂ] K, (∀ p : P, T (I p) = p.val) ∧ ‖I‖ ≤ (1 - δ)⁻¹ := by
  let P := LinearMap.range T.toLinearMap
  have hgap : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hLower (p : K) : (1 - δ) * ‖p‖ ≤ ‖T p‖ := by
    have hd := norm_sub_norm_le p.val (T p)
    rw [norm_sub_rev] at hd
    change ‖p‖ - ‖T p‖ ≤ _ at hd
    linarith only [hd, hclose p]
  have hInjective : Function.Injective T.toLinearMap := by
    intro x y hxy
    have he : T (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have h := hLower (x - y)
    rw [he, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hgap)
      (norm_nonneg _)))
  let e : K ≃ₗ[ℂ] P := LinearEquiv.ofInjective T.toLinearMap hInjective
  have hInv (p : P) : T (e.symm p) = p.val := congrArg Subtype.val (e.apply_symm_apply p)
  have hBound (p : P) : ‖e.symm p‖ ≤ (1 - δ)⁻¹ * ‖p‖ := by
    rw [← div_eq_inv_mul, le_div_iff₀ hgap, mul_comm]
    simpa only [hInv] using hLower (e.symm p)
  let I : P →L[ℂ] K := e.symm.toLinearMap.mkContinuous _ hBound
  exact ⟨I, hInv, I.opNorm_le_bound (inv_nonneg.mpr hgap.le) hBound⟩

private theorem norm_fullGroundCutoffProjection_le_of_source_test
    (K : Submodule ℂ H) (T : K →L[ℂ] H) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hclose : ∀ p : K, ‖T p - p.val‖ ≤ δ * ‖p‖)
    (q : LinearMap.range T.toLinearMap) (f : H)
    (hq : f - q.val ∈ (LinearMap.range T.toLinearMap)ᗮ)
    (p : K) (hp : T p = q.val) (hpNorm : ‖p‖ ≤ (1 - δ)⁻¹ * ‖q‖)
    {ε : ℝ} (hε : 0 ≤ ε) (hSource : ∀ p : K, ‖inner ℂ p.val f‖ ≤ ε * ‖p‖) :
    ‖q‖ ≤ (δ * ‖f‖ + ε) / (1 - δ) := by
  have hN : 0 ≤ δ * ‖f‖ + ε := by positivity
  have hD : 0 < 1 - δ := sub_pos.mpr hδ₁
  by_cases h : ‖q‖ = 0
  · rw [h]
    exact div_nonneg hN hD.le
  have hqPos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hOrth := (Submodule.mem_orthogonal _ _).mp hq q.val q.property
  rw [inner_sub_right, sub_eq_zero] at hOrth
  have hSplit : inner ℂ (T p) f = inner ℂ (T p - p.val) f + inner ℂ p.val f := by
    rw [inner_sub_left, sub_add_cancel]
  have hqq : ‖inner ℂ q.val q.val‖ = ‖q‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow]
    change ‖(‖q.val‖ : ℂ)‖ ^ 2 = ‖q.val‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hBound : ‖q‖ ^ 2 ≤ ((δ * ‖f‖ + ε) / (1 - δ)) * ‖q‖ := calc
    ‖q‖ ^ 2 = ‖inner ℂ q.val f‖ := by rw [hOrth, hqq]
    _ = ‖inner ℂ (T p - p.val) f + inner ℂ p.val f‖ := by rw [← hp, hSplit]
    _ ≤ ‖inner ℂ (T p - p.val) f‖ + ‖inner ℂ p.val f‖ := norm_add_le _ _
    _ ≤ (δ * ‖p‖) * ‖f‖ + ε * ‖p‖ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hclose p) (norm_nonneg _))) (hSource p)
    _ = (δ * ‖f‖ + ε) * ‖p‖ := by ring
    _ ≤ (δ * ‖f‖ + ε) * ((1 - δ)⁻¹ * ‖q‖) := mul_le_mul_of_nonneg_left hpNorm hN
    _ = ((δ * ‖f‖ + ε) / (1 - δ)) * ‖q‖ := by ring
  rw [pow_two] at hBound
  exact le_of_mul_le_mul_right hBound hqPos

/-- The physical cutoff image of a finite-dimensional ground space has a
bounded graph lift and a graph-valued orthogonal projection. A small source
pairing with the original ground space yields a small graph correction. -/
theorem exists_fullGroundCutoffLift (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    (A : K →L[ℂ] D) (T : K →L[ℂ] H) (J : D →L[ℂ] H)
    (hJT : ∀ p, J (A p) = T p) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hclose : ∀ p : K, ‖T p - p.val‖ ≤ δ * ‖p‖) :
    let P := LinearMap.range T.toLinearMap
    ∃ L : P →L[ℂ] D, ∃ C : H →L[ℂ] D,
      (∀ p : P, J (L p) = p.val) ∧ ‖L‖ ≤ ‖A‖ / (1 - δ) ∧
      (∀ f, J (C f) ∈ P ∧ f - J (C f) ∈ Pᗮ) ∧ ‖C‖ ≤ ‖A‖ / (1 - δ) ∧
      (∀ (f : H) {ε : ℝ}, 0 ≤ ε → (∀ p : K, ‖inner ℂ p.val f‖ ≤ ε * ‖p‖) →
        ‖J (C f)‖ ≤ (δ * ‖f‖ + ε) / (1 - δ) ∧
        ‖C f‖ ≤ ‖A‖ * (δ * ‖f‖ + ε) / (1 - δ) ^ 2) := by
  let P := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ P := Module.Finite.range T.toLinearMap
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  obtain ⟨I, hI, hInorm⟩ := exists_fullGroundCutoffRangeInverse K T hδ₁ hclose
  let L : P →L[ℂ] D := A.comp I
  let C : H →L[ℂ] D := L.comp P.orthogonalProjection
  have hL (p : P) : J (L p) = p.val := by
    change J (A (I p)) = p.val
    rw [hJT, hI]
  have hLNorm : ‖L‖ ≤ ‖A‖ / (1 - δ) := calc
    _ ≤ ‖A‖ * ‖I‖ := A.opNorm_comp_le I
    _ ≤ ‖A‖ * (1 - δ)⁻¹ := mul_le_mul_of_nonneg_left hInorm (norm_nonneg A)
    _ = _ := (div_eq_mul_inv _ _).symm
  have hC (f : H) : J (C f) = P.starProjection f := by
    change J (L (P.orthogonalProjection f)) = (P.orthogonalProjection f).val
    exact hL _
  refine ⟨L, C, hL, hLNorm, fun f => ?_, ?_, fun f ε hε hSource => ?_⟩
  · rw [hC]
    exact ⟨P.starProjection_apply_mem f, P.sub_starProjection_mem_orthogonal f⟩
  · calc
      _ ≤ ‖L‖ * ‖P.orthogonalProjection‖ := L.opNorm_comp_le _
      _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left P.orthogonalProjection_norm_le (norm_nonneg L)
      _ ≤ _ := by rw [mul_one]; exact hLNorm
  let q := P.orthogonalProjection f
  have hqNorm := norm_fullGroundCutoffProjection_le_of_source_test K T hδ₀ hδ₁ hclose q f
    (P.sub_starProjection_mem_orthogonal f) (I q) (hI q)
    ((I.le_opNorm q).trans (mul_le_mul_of_nonneg_right hInorm (norm_nonneg q))) hε hSource
  refine ⟨by rw [hC]; exact hqNorm, ?_⟩
  have hD : 1 - δ ≠ 0 := (sub_pos.mpr hδ₁).ne'
  calc
    ‖C f‖ = ‖L q‖ := rfl
    _ ≤ ‖L‖ * ‖q‖ := L.le_opNorm q
    _ ≤ (‖A‖ / (1 - δ)) * ((δ * ‖f‖ + ε) / (1 - δ)) :=
      mul_le_mul hLNorm hqNorm (norm_nonneg _) (div_nonneg (norm_nonneg A) (sub_nonneg.mpr hδ₁.le))
    _ = _ := by field_simp

end Isomerization
