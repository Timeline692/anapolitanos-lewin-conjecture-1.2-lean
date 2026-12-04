import Isomerization.GroundMixedAxialRotation
import Isomerization.SpatialSO3Axis

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

open private spatialLineReflection_det from Isomerization.SpatialAxisRotations in
/-- A proper spatial rotation sends one ordered orthonormal pair to
another. The correcting rotation fixes the first matched direction. -/
theorem exists_properSpatialRotation_apply_orthonormal_pair {a b c d : Spatial}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hcd : ⟪c, d⟫_ℝ = 0) :
    ∃ U : Spatial ≃ₗᵢ[ℝ] Spatial, U.det = 1 ∧ U a = c ∧ U b = d := by
  obtain ⟨R, hR, hRa⟩ := exists_properSpatialRotation_apply_axis ha hc
  let x := R b
  have hx : ‖x‖ = 1 := (R.norm_map b).trans hb
  have hcx : ⟪c, x⟫_ℝ = 0 := by rw [← hRa, show x = R b from rfl, R.inner_map_map, hab]
  have hT : ∃ T : Spatial ≃ₗᵢ[ℝ] Spatial, T.det = 1 ∧ T c = c ∧ T x = d := by
    by_cases hSum : x + d = 0
    · let T := (ℝ ∙ c).reflection
      refine ⟨T, spatialLineReflection_det (norm_ne_zero_iff.mp (hc.symm ▸ one_ne_zero)),
        Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self c), ?_⟩
      have hxPerp : x ∈ (ℝ ∙ c)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hcx
      change (ℝ ∙ c).reflection x = d
      rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hxPerp]
      exact neg_eq_of_add_eq_zero_left (by simpa only [add_comm] using hSum)
    · let T := spatialAxisRotation x d
      refine ⟨T, spatialAxisRotation_det (norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)) hSum, ?_,
        spatialAxisRotation_apply_axis (hx.trans hd.symm)⟩
      have hOrth₁ : c ∈ (ℝ ∙ x)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hcx
      have hOrth₂ : -c ∈ (ℝ ∙ (x + d))ᗮ := by
        apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        simp only [inner_neg_left, inner_add_right, hcx, hcd, add_zero, neg_zero]
      change (ℝ ∙ (x + d)).reflection ((ℝ ∙ x).reflection c) = c
      rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hOrth₁,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hOrth₂, neg_neg]
  obtain ⟨T, hTdet, hTc, hTx⟩ := hT
  refine ⟨R.trans T, ?_, ?_, hTx⟩
  · change (R.toLinearEquiv.trans T.toLinearEquiv).det = 1
    rw [LinearEquiv.det_trans, hR, hTdet, one_mul]
  · change T (R a) = c
    rw [hRa, hTc]

open private directionReal directionImag directionOfParts directionReal_ofParts
  directionImag_ofParts directionOfParts_real_imag directionReal_dual directionImag_dual
  complexDirection_square_sum_eq_inner_parts from Isomerization.GroundMixedAxialRotation

/-- The standard complex null direction with orthonormal real and imaginary parts. -/
def standardComplexNullDirection : Fin 3 → ℂ :=
  directionOfParts (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)

theorem standardComplexNullDirection_mem_complexNullCone : standardComplexNullDirection ∈ complexNullCone := by
  change (∑ i, standardComplexNullDirection i ^ 2) = 0
  rw [complexDirection_square_sum_eq_inner_parts]
  simp only [standardComplexNullDirection, directionReal_ofParts, directionImag_ofParts,
    real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one,
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.inner_eq_zero (show (0 : Fin 3) ≠ 1 by decide)]
  norm_num

/-- Independent proper rotations and independent complex scales represent
every point of each copy of the null cone from the same fixed direction. -/
theorem exists_complexNullCone_eq_smul_dualRotation (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    ∃ (r : ℂ) (U : SpatialSO3), z = r • complexSpatialDualRotation U.toIsometry standardComplexNullDirection := by
  let a := directionReal z
  let b := directionImag z
  let a₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let b₀ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  change (∑ i, z i ^ 2) = 0 at hz
  have h := complexDirection_square_sum_eq_inner_parts z
  rw [hz] at h
  have hRe := congrArg Complex.re h
  have hIm := congrArg Complex.im h
  have hNormSq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := by
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      real_inner_self_eq_norm_sq] at hRe
    exact sub_eq_zero.mp hRe.symm
  have hNorm : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNormSq
  have hOrth : ⟪a, b⟫_ℝ = 0 := by
    simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add] at hIm
    linarith only [hIm]
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.mp (hNorm.symm.trans (by rw [ha, norm_zero]))
    refine ⟨0, 1, ?_⟩
    rw [zero_smul, ← directionOfParts_real_imag z]
    change directionOfParts a b = 0
    rw [ha, hb]
    funext i
    simp [directionOfParts]
  have haPos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let a' := ‖a‖⁻¹ • a
  let b' := ‖a‖⁻¹ • b
  have ha' : ‖a'‖ = 1 := by rw [show a' = ‖a‖⁻¹ • a from rfl,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr haPos.le), inv_mul_cancel₀ haPos.ne']
  have hb' : ‖b'‖ = 1 := by rw [show b' = ‖a‖⁻¹ • b from rfl,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr haPos.le), ← hNorm, inv_mul_cancel₀ haPos.ne']
  have hab' : ⟪a', b'⟫_ℝ = 0 := by
    simp only [a', b', real_inner_smul_left, real_inner_smul_right, hOrth, mul_zero]
  obtain ⟨R, hR, hRa, hRb⟩ := exists_properSpatialRotation_apply_orthonormal_pair ha' hb'
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 1) hab'
    ((EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1))
  refine ⟨(‖a‖ : ℂ), SpatialSO3.ofIsometry R hR, ?_⟩
  rw [SpatialSO3.toIsometry_ofIsometry]
  let w := complexSpatialDualRotation R standardComplexNullDirection
  have hWre : directionReal w = a' := by
    rw [show w = complexSpatialDualRotation R standardComplexNullDirection from rfl, directionReal_dual,
      standardComplexNullDirection, directionReal_ofParts]
    exact (R.symm_apply_eq).mpr hRa.symm
  have hWim : directionImag w = b' := by
    rw [show w = complexSpatialDualRotation R standardComplexNullDirection from rfl, directionImag_dual,
      standardComplexNullDirection, directionImag_ofParts]
    exact (R.symm_apply_eq).mpr hRb.symm
  change z = (‖a‖ : ℂ) • w
  rw [← directionOfParts_real_imag w, hWre, hWim, ← directionOfParts_real_imag z]
  change directionOfParts a b = (‖a‖ : ℂ) • directionOfParts a' b'
  funext i
  simp only [directionOfParts, a', b', Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [mul_add, ← mul_assoc _ _ Complex.I, ← mul_assoc _ _ (b i : ℂ), ← mul_assoc _ _ (a i : ℂ),
    ← Complex.ofReal_mul, mul_inv_cancel₀ haPos.ne', Complex.ofReal_one, one_mul, one_mul]

/-- Vanishing on the independently rotated common direction implies
vanishing on every pair of complex null directions for a bihomogeneous function. -/
theorem eq_zero_on_independent_complexNullCone_of_angular_eq_zero
    (H : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) (p q : ℕ)
    (hScale : ∀ (r s : ℂ) z w, H (r • z) (s • w) = r ^ p * s ^ q * H z w)
    (hOrbit : ∀ U V : SpatialSO3,
      H (complexSpatialDualRotation U.toIsometry standardComplexNullDirection)
        (complexSpatialDualRotation V.toIsometry standardComplexNullDirection) = 0) :
    ∀ z ∈ complexNullCone, ∀ w ∈ complexNullCone, H z w = 0 := by
  intro z hz w hw
  obtain ⟨r, U, hU⟩ := exists_complexNullCone_eq_smul_dualRotation z hz
  obtain ⟨s, V, hV⟩ := exists_complexNullCone_eq_smul_dualRotation w hw
  rw [hU, hV, hScale, hOrbit, mul_zero]

end Isomerization
