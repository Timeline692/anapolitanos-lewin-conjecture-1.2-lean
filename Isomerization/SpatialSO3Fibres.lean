import Isomerization.SpatialSO3Axis
import Mathlib.Tactic.Group

open Set
open scoped Matrix InnerProductSpace

noncomputable section
namespace Isomerization.SpatialSO3

/-- The third standard coordinate direction. -/
def thirdAxis : UnitSpatialSphere :=
  ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simp⟩

private theorem thirdAxis_apply (i : Fin 3) : thirdAxis.val i = if i = 2 then 1 else 0 := by
  change WithLp.ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) i = _
  rw [EuclideanSpace.ofLp_single, Pi.single_apply]

private theorem axis_third_apply (A : SpatialSO3) (i : Fin 3) : (axis thirdAxis A).val i = A.val i 2 := by
  change WithLp.ofLp (A.val.toEuclideanLin (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) i = A.val i 2
  rw [Matrix.ofLp_toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single_one]
  rfl

private def circleMatrix (z : Circle) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![z.val.re, -z.val.im, 0; z.val.im, z.val.re, 0; 0, 0, 1]

private theorem circleMatrix_mem (z : Circle) : circleMatrix z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hSq : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [circleMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith only [hSq]
  · rw [Matrix.det_fin_three]
    simp [circleMatrix]
    nlinarith only [hSq]

private def circleRotation (z : Circle) : SpatialSO3 := ⟨circleMatrix z, circleMatrix_mem z⟩

private theorem continuous_circleRotation : Continuous circleRotation := by
  have hRe : Continuous (fun z : Circle => z.val.re) := Complex.continuous_re.comp continuous_subtype_val
  have hIm : Continuous (fun z : Circle => z.val.im) := Complex.continuous_im.comp continuous_subtype_val
  have hRaw : Continuous circleMatrix := by
    apply continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [circleMatrix, hRe, hIm, hIm.neg] <;> exact continuous_const
  exact hRaw.subtype_mk _

private theorem circleRotation_axis (z : Circle) : axis thirdAxis (circleRotation z) = thirdAxis := by
  apply Subtype.ext
  ext i
  change (axis thirdAxis (circleRotation z)).val i = thirdAxis.val i
  rw [axis_third_apply, thirdAxis_apply]
  fin_cases i <;> simp [circleRotation, circleMatrix]

private theorem circleRotation_onto_stabilizer (A : SpatialSO3) (hA : axis thirdAxis A = thirdAxis) :
    ∃ z : Circle, circleRotation z = A := by
  have hCol (i : Fin 3) : A.val i 2 = if i = 2 then 1 else 0 := by
    rw [← axis_third_apply, hA, thirdAxis_apply]
  obtain ⟨hOrth, hDet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
  have hRow (j : Fin 3) : A.val 2 j = if j = 2 then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 j)
      ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hOrth)
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hCol, Matrix.one_apply, eq_comm] using h
  let N : Matrix (Fin 2) (Fin 2) ℝ := !![A.val 0 0, A.val 0 1; A.val 1 0, A.val 1 1]
  have hN : N ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    apply Matrix.mem_specialOrthogonalGroup_iff.mpr
    constructor
    · apply (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr
      ext i j
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i.castSucc j.castSucc)
        ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hOrth)
      fin_cases i <;> fin_cases j <;>
        simpa [N, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.one_apply, hCol] using h
    · rw [Matrix.det_fin_two]
      simpa [N, Matrix.det_fin_three, hCol, hRow] using hDet
  obtain ⟨hDiag, hOff, hSq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hN
  let z : ℂ := ⟨A.val 0 0, -A.val 0 1⟩
  have hzSq : Complex.normSq z = 1 := by
    simp only [z, Complex.normSq_apply, neg_mul_neg]
    simpa only [N, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pow_two] using hSq
  have hz : ‖z‖ = 1 := by
    have h := (Complex.normSq_eq_norm_sq z).symm.trans hzSq
    exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (h.trans (one_pow 2).symm)
  let u : Circle := ⟨z, by
    change z ∈ Metric.sphere (0 : ℂ) 1
    rwa [Metric.mem_sphere, dist_zero_right]⟩
  refine ⟨u, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circleRotation, circleMatrix, u, z, hCol, hRow, N] at hDiag hOff ⊢ <;>
    linarith only [hDiag, hOff]

/-- The upper-left rotation block identifies the standard-axis stabilizer
homeomorphically with the unit circle. -/
def thirdAxisFibreHomeomorph : Circle ≃ₜ ↥(axis thirdAxis ⁻¹' {thirdAxis}) := by
  let K := axis thirdAxis ⁻¹' {thirdAxis}
  let f : Circle → K := fun z => ⟨circleRotation z, circleRotation_axis z⟩
  have hInj : Function.Injective f := by
    intro z w h
    apply Circle.ext
    apply Complex.ext
    · exact congrArg (fun r : K => r.val.val 0 0) h
    · exact congrArg (fun r : K => r.val.val 1 0) h
  have hSurj : Function.Surjective f := by
    intro A
    obtain ⟨z, hz⟩ := circleRotation_onto_stabilizer A.val A.property
    exact ⟨z, Subtype.ext hz⟩
  let e := Equiv.ofBijective f ⟨hInj, hSurj⟩
  have hCont : Continuous e := continuous_circleRotation.subtype_mk _
  exact hCont.homeoOfEquivCompactToT2

/-- The standard-axis stabilizer is the continuous image of the unit circle
of planar rotations. -/
theorem isPathConnected_thirdAxis_fibre : IsPathConnected (axis thirdAxis ⁻¹' {thirdAxis}) := by
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ ℂ by rw [Complex.finrank_real_complex]; decide)
  letI : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hRank (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1))
  have hEq : circleRotation '' (univ : Set Circle) = axis thirdAxis ⁻¹' {thirdAxis} := by
    ext A
    constructor
    · rintro ⟨z, _, rfl⟩
      exact circleRotation_axis z
    · intro h
      obtain ⟨z, hz⟩ := circleRotation_onto_stabilizer A h
      exact ⟨z, mem_univ _, hz⟩
  exact hEq ▸ (isPathConnected_univ : IsPathConnected (univ : Set Circle)).image continuous_circleRotation

/-- Each prescribed image of a unit axis has a path-connected rotation fibre.
Transport the standard circle stabilizer by fixed left and right rotations. -/
theorem isPathConnected_axis_fibre (a b : UnitSpatialSphere) : IsPathConnected (axis a ⁻¹' {b}) := by
  obtain ⟨A, hA⟩ := axis_surjective thirdAxis a
  obtain ⟨B, hB⟩ := axis_surjective thirdAxis b
  have hInvA : axis a A⁻¹ = thirdAxis := by rw [← hA, ← axis_mul, inv_mul_cancel, axis_one]
  have hInvB : axis b B⁻¹ = thirdAxis := by rw [← hB, ← axis_mul, inv_mul_cancel, axis_one]
  let translateFibre (Q : SpatialSO3) := B * Q * A⁻¹
  have hContinuous : Continuous translateFibre := by
    have hRaw : Continuous (fun Q : SpatialSO3 => B.val * Q.val * (A⁻¹).val) :=
      (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
    exact hRaw.subtype_mk _
  have hEq : translateFibre '' (axis thirdAxis ⁻¹' {thirdAxis}) = axis a ⁻¹' {b} := by
    ext C
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      change axis thirdAxis Q = thirdAxis at hQ
      change axis a (B * Q * A⁻¹) = b
      rw [axis_mul, hInvA, axis_mul, hQ, hB]
    · intro hC
      change axis a C = b at hC
      refine ⟨B⁻¹ * C * A, ?_, ?_⟩
      · change axis thirdAxis (B⁻¹ * C * A) = thirdAxis
        rw [axis_mul, hA, axis_mul, hC, hInvB]
      · change B * (B⁻¹ * C * A) * A⁻¹ = C
        group
  exact hEq ▸ isPathConnected_thirdAxis_fibre.image hContinuous

end Isomerization.SpatialSO3
