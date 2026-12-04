import Isomerization.SpatialHessianMatrix
import Isomerization.SpatialSO3Fibres
import Mathlib.LinearAlgebra.Matrix.BilinearForm

open scoped Matrix InnerProductSpace

noncomputable section
namespace Isomerization

/-- A symmetric matrix with decoupled positive radial entry and a strictly
negative tangential Schur complement has positive determinant. -/
theorem det_pos_of_radial_tangential_matrix {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hSym : Aᵀ = A) (hrad : 0 < A 2 2) (h02 : A 0 2 = 0) (h12 : A 1 2 = 0)
    (h00 : A 0 0 < 0) (hSchur : A 1 1 - (A 0 1)^2 / A 0 0 < 0) : 0 < A.det := by
  have hSwap (i j : Fin 3) : A j i = A i j :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hSym
  have hMinor : 0 < A 0 0 * A 1 1 - (A 0 1)^2 := by
    calc
      0 < A 0 0 * (A 1 1 - (A 0 1)^2 / A 0 0) := mul_pos_of_neg_of_neg h00 hSchur
      _ = _ := by field_simp [h00.ne]
  have hDet : A.det = (A 0 0 * A 1 1 - (A 0 1)^2) * A 2 2 := by
    rw [Matrix.det_fin_three, hSwap 0 1, hSwap 0 2, hSwap 1 2, h02, h12]
    ring
  rw [hDet]
  exact mul_pos hMinor hrad

/-- In three dimensions, the radial and tangential Hessian signs at a
positive extremum imply a positive determinant in the spatial basis. -/
theorem det_pos_of_radial_tangential_bilinForm (H : LinearMap.BilinForm ℝ Spatial)
    (x : UnitSpatialSphere) (hSym : ∀ v w, H v w = H w v)
    (hrad : 0 < H x.val x.val)
    (hmixed : ∀ v : Spatial, ⟪x.val, v⟫_ℝ = 0 → H x.val v = 0)
    (htangent : ∀ v : Spatial, v ≠ 0 → ⟪x.val, v⟫_ℝ = 0 → H v v < 0) :
    0 < (BilinForm.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis H).det := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨U, hu⟩ := SpatialSO3.axis_surjective SpatialSO3.thirdAxis x
  let w := e.map (SpatialSO3.toIsometry U)
  have hw₂ : w 2 = x.val := by
    change SpatialSO3.toIsometry U (e 2) = x.val
    rw [show e 2 = EuclideanSpace.single (2 : Fin 3) 1 from EuclideanSpace.basisFun_apply (Fin 3) ℝ 2]
    exact congrArg Subtype.val hu
  have hPerp (i : Fin 3) (hi : i ≠ 2) : ⟪x.val, w i⟫_ℝ = 0 := by
    rw [← hw₂]
    exact w.orthonormal.inner_eq_zero hi.symm
  have h0 : H (w 0) (w 0) < 0 := htangent _ (w.toBasis.ne_zero 0) (hPerp 0 (by decide))
  let t := H (w 0) (w 1) / H (w 0) (w 0)
  let v : Spatial := w 1 - t • w 0
  have hvOrth : ⟪x.val, v⟫_ℝ = 0 := by
    change ⟪x.val, w 1 - t • w 0⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hPerp 0 (by decide), hPerp 1 (by decide), mul_zero,
      sub_zero]
  have hvInner : ⟪w 1, v⟫_ℝ = 1 := by
    change ⟪w 1, w 1 - t • w 0⟫_ℝ = 1
    rw [inner_sub_right, real_inner_smul_right,
      w.orthonormal.inner_eq_zero (show (1 : Fin 3) ≠ 0 by decide), mul_zero, sub_zero,
      real_inner_self_eq_norm_sq, w.orthonormal.norm_eq_one 1, one_pow]
  have hvNe : v ≠ 0 := by
    intro hv
    rw [hv, inner_zero_right] at hvInner
    exact zero_ne_one hvInner
  have hvValue : H v v = H (w 1) (w 1) - (H (w 0) (w 1))^2 / H (w 0) (w 0) := by
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hSym (w 1) (w 0), t]
    field_simp [h0.ne]
    ring
  have hSchur := htangent v hvNe hvOrth
  rw [hvValue] at hSchur
  let A := BilinForm.toMatrix e.toBasis H
  let C := BilinForm.toMatrix w.toBasis H
  have hC (i j : Fin 3) : C i j = H (w i) (w j) :=
    BilinForm.toMatrix_apply _ _ _ _
  have hCSym : Cᵀ = C := by
    ext i j
    rw [Matrix.transpose_apply, hC, hC, hSym]
  have hCRad : 0 < C 2 2 := by rw [hC, hw₂]; exact hrad
  have hCZero (i : Fin 3) (hi : i ≠ 2) : C i 2 = 0 := by
    rw [hC, hw₂, hSym]
    exact hmixed _ (hPerp i hi)
  have hCPos : 0 < C.det :=
    det_pos_of_radial_tangential_matrix hCSym hCRad (hCZero 0 (by decide)) (hCZero 1 (by decide))
      (by simpa only [hC] using h0) (by simpa only [hC] using hSchur)
  let D := e.toBasis.toMatrix w.toBasis
  have hDOrth : D ∈ Matrix.orthogonalGroup (Fin 3) ℝ := e.toMatrix_orthonormalBasis_mem_orthogonal w
  have hDProd : D * Dᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hDOrth
  have hDSq : D.det * D.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hDProd
  have hchange : Dᵀ * A * D = C := BilinForm.toMatrix_mul_basis_toMatrix _ _ _
  have hDetEq : C.det = A.det := by
    rw [← hchange, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_right_comm D.det A.det D.det, hDSq, one_mul]
  exact hDetEq ▸ hCPos

private def hessianBilinForm (f : Spatial → ℝ) (x : Spatial) : LinearMap.BilinForm ℝ Spatial :=
  (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ f) x).toLinearMap

private theorem hessianBilinForm_toMatrix (f : Spatial → ℝ) (x : Spatial) :
    BilinForm.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (hessianBilinForm f x) =
      spatialHessianMatrix f x := by
  ext i j
  rw [BilinForm.toMatrix_apply]
  rfl

/-- A positive radial Hessian, zero mixed terms, and a strictly negative
tangential Hessian give a positive spatial Hessian determinant. -/
theorem det_spatialHessianMatrix_pos_of_radial_tangent {f : Spatial → ℝ} (x : UnitSpatialSphere)
    (hf : ContDiffAt ℝ 2 f x.val)
    (hrad : 0 < fderiv ℝ (fderiv ℝ f) x.val x.val x.val)
    (hmixed : ∀ v : Spatial, ⟪x.val, v⟫_ℝ = 0 → fderiv ℝ (fderiv ℝ f) x.val x.val v = 0)
    (htangent : ∀ v : Spatial, v ≠ 0 → ⟪x.val, v⟫_ℝ = 0 → fderiv ℝ (fderiv ℝ f) x.val v v < 0) :
    0 < (spatialHessianMatrix f x.val).det := by
  rw [← hessianBilinForm_toMatrix]
  exact det_pos_of_radial_tangential_bilinForm (hessianBilinForm f x.val) x
    (fun v w => (hf.isSymmSndFDerivAt (by norm_num)).eq v w) hrad hmixed htangent

/-- Reversing the radial and tangential signs reverses the determinant sign
in three dimensions. -/
theorem det_spatialHessianMatrix_neg_of_radial_tangent {f : Spatial → ℝ} (x : UnitSpatialSphere)
    (hf : ContDiffAt ℝ 2 f x.val)
    (hrad : fderiv ℝ (fderiv ℝ f) x.val x.val x.val < 0)
    (hmixed : ∀ v : Spatial, ⟪x.val, v⟫_ℝ = 0 → fderiv ℝ (fderiv ℝ f) x.val x.val v = 0)
    (htangent : ∀ v : Spatial, v ≠ 0 → ⟪x.val, v⟫_ℝ = 0 → 0 < fderiv ℝ (fderiv ℝ f) x.val v v) :
    (spatialHessianMatrix f x.val).det < 0 := by
  have hPos := det_pos_of_radial_tangential_bilinForm (-(hessianBilinForm f x.val)) x
    (fun v w => congrArg (fun y : ℝ => -y) ((hf.isSymmSndFDerivAt (by norm_num)).eq v w))
    (neg_pos.mpr hrad)
    (fun v hv => neg_eq_zero.mpr (hmixed v hv))
    (fun v hv0 hv => neg_neg_of_pos (htangent v hv0 hv))
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hNegMatrix : BilinForm.toMatrix e (-hessianBilinForm f x.val) =
      -(BilinForm.toMatrix e (hessianBilinForm f x.val)) :=
    map_neg (BilinForm.toMatrix e) (hessianBilinForm f x.val)
  rw [hNegMatrix, hessianBilinForm_toMatrix, Matrix.det_neg, Fintype.card_fin] at hPos
  norm_num at hPos
  exact hPos

end Isomerization
