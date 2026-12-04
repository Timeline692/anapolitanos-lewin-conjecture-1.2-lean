import Isomerization.CoulombDipoleQuadrupole
import Isomerization.DipoleExteriorFrames
import Isomerization.QuadrupoleAngularZeroExit

open InnerProductSpace Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem inner_toEuclideanLin (Q : M) (x y : Spatial) :
    ⟪Q.toEuclideanLin x, y⟫_ℝ = ∑ i, ∑ j, Q i j * x j * y i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rfl

private theorem matrix_toEuclideanLin_mul (Q R : M) (x : Spatial) :
    (Q * R).toEuclideanLin x = Q.toEuclideanLin (R.toEuclideanLin x) := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change WithLp.ofLp ((Q * R).toEuclideanLin x) = WithLp.ofLp (Q.toEuclideanLin (R.toEuclideanLin x))
  rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
    Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]

private theorem inverse_val_transpose (U : SpatialSO3) : U⁻¹.val = U.valᵀ := by
  rfl

private theorem tracefree_quadrupole_field_zeros (Q : M) (hQS : Qᵀ = Q)
    (hQT : Q.trace = 0) (hQ : Q ≠ 0) :
    {z : UnitSpatialSphere | Q.toEuclideanLin z.val = 0}.Countable := by
  let P := spatialQuadratic (Q 0 0) (Q 1 1) (Q 2 2) (Q 0 1) (Q 0 2) (Q 1 2)
  have hSym (i j : Fin 3) : Q j i = Q i j := congrArg (fun R : M => R i j) hQS
  have hTrace : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hQT
  have hNonzero : ¬ (Q 0 0 = 0 ∧ Q 1 1 = 0 ∧ Q 2 2 = 0 ∧ Q 0 1 = 0 ∧ Q 0 2 = 0 ∧ Q 1 2 = 0) := by
    rintro ⟨h₀₀, h₁₁, h₂₂, h₀₁, h₀₂, h₁₂⟩
    apply hQ
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;>
      first | assumption | exact (hSym 0 1).trans h₀₁ | exact (hSym 0 2).trans h₀₂ | exact (hSym 1 2).trans h₁₂
  have hP (x : Spatial) : P x = ⟪Q.toEuclideanLin x, x⟫_ℝ := by
    simp only [P, spatialQuadratic, inner_toEuclideanLin, Fin.sum_univ_three, hSym 0 1, hSym 0 2, hSym 1 2]
    ring
  have hD (x y : Spatial) : fderiv ℝ P x y = 2 * ⟪Q.toEuclideanLin x, y⟫_ℝ := by
    simp only [P, fderiv_spatialQuadratic_apply, inner_toEuclideanLin, Fin.sum_univ_three,
      hSym 0 1, hSym 0 2, hSym 1 2]
    ring
  apply ((finite_spherical_singularZeros_spatialQuadratic hTrace hNonzero).preimage
    Subtype.val_injective.injOn).countable.mono
  intro z hz
  change Q.toEuclideanLin z.val = 0 at hz
  change ‖z.val‖ = 1 ∧ P z.val = 0 ∧ ∀ y, ⟪z.val, y⟫_ℝ = 0 → fderiv ℝ P z.val y = 0
  refine ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using z.property, ?_, fun y _ => ?_⟩
  · rw [hP, hz, inner_zero_left]
  · rw [hD, hz, inner_zero_left, mul_zero]

/-- The exact product coefficient of bidegree `(2,1)` has a path-connected
negative set for a nonzero symmetric traceless quadrupole and a dipole. -/
theorem isPathConnected_productQuadrupoleDipole_negative (e ν : UnitSpatialSphere)
    (Q : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hQ : Q ≠ 0) :
    IsPathConnected {U : Frames | -coulombDipoleQuadrupoleBilinear e.val
      (toIsometry U.2 ν.val) (rotateQuadrupole U.1 Q) < 0} := by
  let g (z : UnitSpatialSphere) := (3 : ℝ) • Q.toEuclideanLin z.val -
    ((15 / 2 : ℝ) * ⟪z.val, Q.toEuclideanLin z.val⟫_ℝ) • z.val
  let L := Q.toEuclideanLin.toContinuousLinearMap
  have hL : Continuous (fun z : UnitSpatialSphere => Q.toEuclideanLin z.val) :=
    L.continuous.comp continuous_subtype_val
  have hg : Continuous g := (continuous_const.smul hL).sub
    ((continuous_const.mul (continuous_subtype_val.inner hL)).smul continuous_subtype_val)
  have hZeros : {z | g z = 0}.Countable := by
    apply (tracefree_quadrupole_field_zeros Q hQS hQT hQ).mono
    intro z hz
    change g z = 0 at hz
    change Q.toEuclideanLin z.val = 0
    have hzNorm : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have hInner := congrArg (fun x : Spatial => ⟪z.val, x⟫_ℝ) hz
    simp only [g, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hzNorm,
      one_pow, mul_one, inner_zero_right] at hInner
    have hScalar : ⟪z.val, Q.toEuclideanLin z.val⟫_ℝ = 0 := by linarith
    simp only [g, hScalar, mul_zero, zero_smul, sub_zero] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hPair (U V : SpatialSO3) :
      ⟪toIsometry U (g (axis e U⁻¹)), (axis ν V).val⟫_ℝ =
        -coulombDipoleQuadrupoleBilinear e.val (toIsometry V ν.val) (rotateQuadrupole U Q) := by
    have hAxis : toIsometry U (axis e U⁻¹).val = e.val := congrArg Subtype.val <| calc
      axis (axis e U⁻¹) U = axis e (U * U⁻¹) := (axis_mul e U U⁻¹).symm
      _ = e := by rw [mul_inv_cancel, axis_one]
    have hRot : (rotateQuadrupole U Q).toEuclideanLin e.val =
        toIsometry U (Q.toEuclideanLin (axis e U⁻¹).val) := by
      change (U.val * Q * U.valᵀ).toEuclideanLin e.val = _
      simp only [matrix_toEuclideanLin_mul, ← inverse_val_transpose, ← toIsometry_apply]
      rfl
    have hProjection : ⟪(axis e U⁻¹).val, Q.toEuclideanLin (axis e U⁻¹).val⟫_ℝ =
        ⟪e.val, (rotateQuadrupole U Q).toEuclideanLin e.val⟫_ℝ := by
      rw [hRot, ← hAxis, (toIsometry U).inner_map_map]
    change ⟪toIsometry U (g (axis e U⁻¹)), toIsometry V ν.val⟫_ℝ = _
    simp only [g, map_sub, map_smul, hAxis, hProjection, ← hRot, inner_sub_left, real_inner_smul_left,
      coulombDipoleQuadrupoleBilinear_apply]
    rw [real_inner_comm ((rotateQuadrupole U Q).toEuclideanLin e.val) (toIsometry V ν.val)]
    ring
  simpa only [hPair] using isPathConnected_attractiveDipoleFrames e ν hg hZeros

end Isomerization.SpatialSO3
