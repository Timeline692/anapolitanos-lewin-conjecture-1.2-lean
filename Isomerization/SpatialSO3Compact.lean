import Isomerization.SpatialSO3Topology

open Set
open scoped Matrix

namespace Isomerization.SpatialSO3

private theorem rowSquareSum (A : SpatialSO3) (i : Fin 3) :
    (A.val i 0)^2 + (A.val i 1)^2 + (A.val i 2)^2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i)
    ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1)
  simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two] using h

/-- Real three-dimensional rotations are a closed subset of the compact
cube of entry values between −1 and 1. -/
theorem isCompact_specialOrthogonalGroup :
    IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let R := Matrix (Fin 3) (Fin 3) ℝ
  have hProduct : Continuous (fun A : R => A * Aᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  have hDet : Continuous (fun A : R => A.det) := continuous_id.matrix_det
  have hClosed : IsClosed (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set R) := by
    have hEq : (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set R) =
        {A | A * Aᵀ = 1} ∩ {A | A.det = 1} := by
      ext A
      exact Matrix.mem_specialOrthogonalGroup_iff.trans
        ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).and Iff.rfl)
    rw [hEq]
    exact (isClosed_eq hProduct continuous_const).inter (isClosed_eq hDet continuous_const)
  have hCube : IsCompact ((Icc (-1 : ℝ) 1).matrix : Set R) := isCompact_Icc.matrix
  refine hCube.of_isClosed_subset hClosed ?_
  intro A hA
  let U : SpatialSO3 := ⟨A, hA⟩
  apply Set.mem_matrix.mpr
  intro i j
  change U.val i j ∈ Icc (-1 : ℝ) 1
  rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]
  have hRow := rowSquareSum U i
  fin_cases j
  · change (U.val i 0)^2 ≤ 1
    linarith only [hRow, sq_nonneg (U.val i 1), sq_nonneg (U.val i 2)]
  · change (U.val i 1)^2 ≤ 1
    linarith only [hRow, sq_nonneg (U.val i 0), sq_nonneg (U.val i 2)]
  · change (U.val i 2)^2 ≤ 1
    linarith only [hRow, sq_nonneg (U.val i 0), sq_nonneg (U.val i 1)]

instance : CompactSpace SpatialSO3 := isCompact_iff_compactSpace.mp isCompact_specialOrthogonalGroup

end Isomerization.SpatialSO3
