import Isomerization.TraceOrbitCritical
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Group

open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

private theorem exists_fixed_axis (A : SpatialSO3) : ∃ a : UnitSpatialSphere, axis a A = a := by
  let M := A.val
  obtain ⟨hOrth, hDet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
  have hOrtho : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hOrth
  have hProd : -(M - 1) * Mᵀ = (M - 1)ᵀ := by
    rw [neg_mul, sub_mul, one_mul, hOrtho, Matrix.transpose_sub, Matrix.transpose_one, neg_sub]
  have hDet' : M.det = 1 := hDet
  have hDetZero : (M - 1).det = 0 := by
    have h := congrArg Matrix.det hProd
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_transpose, Matrix.det_transpose, hDet'] at h
    norm_num at h
    linarith
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetZero
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  let x : Spatial := WithLp.toLp 2 v
  have hx : x ≠ 0 := by
    intro h
    exact hv (congrArg WithLp.ofLp h)
  have hFixX : toIsometry A x = x := by
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    change WithLp.ofLp (toIsometry A x) = WithLp.ofLp x
    rw [toIsometry_apply, Matrix.ofLp_toEuclideanLin_apply]
    exact hMv
  let a : UnitSpatialSphere := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  refine ⟨a, Subtype.ext ?_⟩
  change toIsometry A (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x
  rw [map_smul, hFixX]

private theorem thirdAxis_stabilizer_eq_planeRotation (A : SpatialSO3) (ha : axis thirdAxis A = thirdAxis) :
    ∃ t : ℝ, planeRotation 0 1 (by decide) t = A := by
  let B : ↥(axis thirdAxis ⁻¹' {thirdAxis}) := ⟨A, ha⟩
  obtain ⟨z, hz⟩ := thirdAxisFibreHomeomorph.surjective B
  have hzNorm : ‖z.val‖ = 1 := Circle.norm_coe z
  have hCos : Real.cos (Complex.arg z.val) = z.val.re := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp (hzNorm.symm ▸ one_ne_zero)), hzNorm, div_one]
  have hSin : Real.sin (Complex.arg z.val) = z.val.im := by
    rw [Complex.sin_arg, hzNorm, div_one]
  refine ⟨Complex.arg z.val, ?_⟩
  have hA : !![z.val.re, -z.val.im, 0; z.val.im, z.val.re, 0; 0, 0, 1] = A.val :=
    congrArg (fun a : ↥(axis thirdAxis ⁻¹' {thirdAxis}) => a.val.val) hz
  apply Subtype.ext
  rw [← hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeRotation_val, planeMatrix, hCos, hSin]

/-- Every proper three-dimensional rotation is conjugate to a coordinate-plane
rotation. Its fixed axis is obtained from odd dimension and determinant one. -/
theorem exists_conj_planeRotation (A : SpatialSO3) :
    ∃ (U : SpatialSO3) (t : ℝ), U * planeRotation 0 1 (by decide) t * U⁻¹ = A := by
  obtain ⟨a, ha⟩ := exists_fixed_axis A
  obtain ⟨U, hU⟩ := axis_surjective thirdAxis a
  have hInv : axis a U⁻¹ = thirdAxis := by
    rw [← hU, ← axis_mul, inv_mul_cancel, axis_one]
  have hFixed : axis thirdAxis (U⁻¹ * A * U) = thirdAxis := by
    simp only [axis_mul, hU, ha, hInv]
  obtain ⟨t, ht⟩ := thirdAxis_stabilizer_eq_planeRotation _ hFixed
  refine ⟨U, t, ?_⟩
  rw [ht]
  group

end Isomerization.SpatialSO3
