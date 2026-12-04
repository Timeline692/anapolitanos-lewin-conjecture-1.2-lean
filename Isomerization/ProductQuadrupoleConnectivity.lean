import Isomerization.CoulombQuadrupoleAngular
import Isomerization.CoulombQuadrupoleFrames

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- Realize any symmetric traceless tensor by signed antipodal pairs along its principal axes. -/
private theorem exists_neutral_antipodal_quadrupole (Q : M) (hQ : Qᵀ = Q)
    (hTrace : Q.trace = 0) :
    ∃ (q : Fin 3 × Bool → ℝ) (x : Fin 3 × Bool → Spatial),
      (∑ i, q i = 0) ∧ chargeDipole q x = 0 ∧ chargeQuadrupoleTensor q x = Q := by
  obtain ⟨Z, a, b, c, _, _, hDiag⟩ := exists_proper_ascending_diagonalization Q hQ
  let v : Fin 3 → ℝ := ![a,b,c]
  let q (i : Fin 3 × Bool) := v i.1 / 2
  let axis (i : Fin 3) : Spatial := EuclideanSpace.single i 1
  let x (i : Fin 3 × Bool) : Spatial := if i.2 then axis i.1 else -axis i.1
  have hTraceD : (Matrix.diagonal v).trace = 0 := by
    rw [← trace_orbit_tensor _ Z, ← hDiag, hTrace]
  have hq : ∑ i, q i = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, q, add_halves]
    rwa [← Matrix.trace_diagonal]
  have hx : chargeDipole q x = 0 := by
    simp only [chargeDipole, Fintype.sum_prod_type, Fintype.sum_bool, q, x,
      Bool.false_eq_true, if_false, if_true, smul_neg, add_neg_cancel, Finset.sum_const_zero]
  have hOuter (u : Spatial) : spatialOuter (-u) (-u) = spatialOuter u u := by
    ext i j
    simp [spatialOuter, Matrix.vecMulVec_apply]
  have hSecond : (∑ i, q i • spatialOuter (x i) (x i)) = Matrix.diagonal v := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, v i • spatialOuter (axis i) (axis i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fintype.sum_bool, q, x, Bool.false_eq_true, if_false, if_true, hOuter,
          ← add_smul, add_halves]
      _ = _ := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spatialOuter,
          Matrix.vecMulVec_apply, axis, EuclideanSpace.ofLp_single, Pi.single_apply]
        by_cases hij : i = j
        · subst j
          rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single i]
          · simp
          · intro k _ hki
            simp [Ne.symm hki]
          · simp
        · rw [Matrix.diagonal_apply_ne _ hij]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hki : k = i
          · subst k
            simp [Ne.symm hij]
          · simp [Ne.symm hki]
  refine ⟨q, fun i => toIsometry Z (x i), hq, ?_, ?_⟩
  · rw [chargeDipole_rotate, hx, map_zero]
  · rw [chargeQuadrupoleTensor_rotate, hDiag]
    simp only [chargeQuadrupoleTensor, hSecond, hTraceD, zero_div, zero_smul, sub_zero]
    rfl

/-- For two nonzero symmetric traceless quadrupoles with independent body rotations,
the set where their Coulomb pairing is strictly negative is path-connected. -/
theorem isPathConnected_productQuadrupole_negative (e : UnitSpatialSphere) (Q P : M)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (hP : Pᵀ = P) (hPt : P.trace = 0) (hPn : P ≠ 0) :
    IsPathConnected {U : SpatialSO3 × SpatialSO3 |
      jointQuadrupoleAngular (coulombQuadrupoleBilinear e.val)
        (fun _ : Unit => Q) (fun _ : Unit => P) U < 0} := by
  obtain ⟨q, x, hq, hx, hQrep⟩ := exists_neutral_antipodal_quadrupole Q hQ hQt
  obtain ⟨r, y, hr, hy, hPrep⟩ := exists_neutral_antipodal_quadrupole P hP hPt
  have he : ‖e.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hEq (U : SpatialSO3 × SpatialSO3) :
      chargeCrossSum q r (fun i j => coulombMultipoleCoeff e.val
        (toIsometry U.2 (y j) - toIsometry U.1 (x i)) 4) =
        jointQuadrupoleAngular (coulombQuadrupoleBilinear e.val)
          (fun _ : Unit => Q) (fun _ : Unit => P) U := by
    have hx' : chargeDipole q (fun i => toIsometry U.1 (x i)) = 0 := by
      rw [chargeDipole_rotate, hx, map_zero]
    have hy' : chargeDipole r (fun i => toIsometry U.2 (y i)) = 0 := by
      rw [chargeDipole_rotate, hy, map_zero]
    rw [chargeCrossSum_quartic_eq_quadrupoleBilinear _ _ _ _ _ he hq hr hx' hy',
      chargeQuadrupoleTensor_rotate, chargeQuadrupoleTensor_rotate, hQrep, hPrep,
      jointQuadrupoleAngular, Fintype.sum_unique]
    rfl
  simpa only [hEq] using
    isPathConnected_chargeCrossSum_quadrupoleQuadrupole q r x y e hq hr hx hy
      (hQrep.symm ▸ hQn) (hPrep.symm ▸ hPn)

end Isomerization.SpatialSO3
