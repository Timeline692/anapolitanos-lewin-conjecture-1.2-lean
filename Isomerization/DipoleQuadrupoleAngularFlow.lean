import Isomerization.DipoleAngularFlowEigenfunctions
import Isomerization.SpatialJointDiagonalization

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- The traceless part of a rank-one spatial matrix, as a bilinear map. -/
private def tracelessOuter : Spatial →L[ℝ] Spatial →L[ℝ] M :=
  let T (x y : Spatial) : M := spatialOuter x y - (⟪x, y⟫_ℝ / 3) • 1
  let L := LinearMap.mk₂ ℝ T
    (fun x y z => by
      ext i j
      simp [T, spatialOuter, Matrix.vecMulVec_apply, inner_add_left]
      ring)
    (fun c x y => by
      ext i j
      simp [T, spatialOuter, Matrix.vecMulVec_apply, real_inner_smul_left]
      ring)
    (fun x y z => by
      ext i j
      simp [T, spatialOuter, Matrix.vecMulVec_apply, inner_add_right]
      ring)
    (fun c x y => by
      ext i j
      simp [T, spatialOuter, Matrix.vecMulVec_apply, real_inner_smul_right]
      ring)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

private theorem tracelessOuter_apply (x y : Spatial) :
    tracelessOuter x y = spatialOuter x y - (⟪x, y⟫_ℝ / 3) • 1 := rfl

private theorem spatialOuter_basisFun_eq_diagonal (i : Fin 3) :
    spatialOuter (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      Matrix.diagonal (Pi.single i (1 : ℝ)) := by
  classical
  ext j k
  simp only [spatialOuter, Matrix.vecMulVec_apply, EuclideanSpace.basisFun_apply, Matrix.diagonal_apply]
  by_cases h : j = k
  · subst k
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  · by_cases hj : j = i <;> by_cases hk : k = i <;> simp_all

private theorem sum_scaled_spatialOuter_basisFun (d : Fin 3 → ℝ) :
    ∑ i, d i • spatialOuter (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      Matrix.diagonal d := by
  classical
  let L := Matrix.diagonalLinearMap (Fin 3) ℝ ℝ
  simp only [spatialOuter_basisFun_eq_diagonal]
  change ∑ i, d i • L (Pi.single i 1) = L d
  calc
    _ = L (∑ i, d i • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) := by simp only [map_sum, map_smul]
    _ = _ := congrArg L (by
      funext i
      simp [Finset.sum_apply, Pi.single_apply])

private theorem sum_tracelessOuter_basisFun :
    ∑ i : Fin 3, tracelessOuter (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      0 := by
  have h := sum_scaled_spatialOuter_basisFun (fun _ => 1)
  simp only [one_smul, Matrix.diagonal_one] at h
  have hC : (∑ _ : Fin 3, (1 / 3 : ℝ) • (1 : M)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  simp only [tracelessOuter_apply, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow,
    Finset.sum_sub_distrib, h, hC, sub_self]

private theorem trace_hessian_diagonal_bilinear (L : M →L[ℝ] ℝ) (x : Spatial) :
    (spatialHessianMatrix (fun y => L (tracelessOuter y y)) x).trace = 0 := by
  let B : Spatial →L[ℝ] Spatial →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ Spatial M ℝ) L).comp tracelessOuter
  let S : Spatial →L[ℝ] Spatial →L[ℝ] ℝ := B + B.flip
  have hB (u v : Spatial) : B u v = L (tracelessOuter u v) := rfl
  have hD : fderiv ℝ (fun y => L (tracelessOuter y y)) = S := by
    funext y
    change fderiv ℝ (fun z => B z z) y = _
    have h := B.fderiv_of_bilinear (f := id) (g := id) (x := y) differentiableAt_id differentiableAt_id
    rw [fderiv_id] at h
    refine h.trans ?_
    ext v
    rfl
  unfold spatialHessianMatrix
  rw [hD, S.fderiv]
  simp only [Matrix.trace, Matrix.diag, S, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    hB, Finset.sum_add_distrib, ← map_sum, sum_tracelessOuter_basisFun, map_zero, add_zero]

private theorem trace_hessian_linear (L : Spatial →L[ℝ] ℝ) (x : Spatial) :
    (spatialHessianMatrix L x).trace = 0 := by
  have h : fderiv ℝ (fun y => L y) = fun _ => L := funext fun _ => L.fderiv
  simp [spatialHessianMatrix, h, Matrix.trace, Matrix.diag]

private theorem tracelessOuter_self_eq_chargeQuadrupoleTensor (x : Spatial) :
    tracelessOuter x x = chargeQuadrupoleTensor (fun _ : Unit => 1) (fun _ => x) := by
  simp [tracelessOuter_apply, chargeQuadrupoleTensor]

namespace SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem tracelessOuter_rotate (U : SpatialSO3) (x : Spatial) :
    tracelessOuter (toIsometry U x) (toIsometry U x) = U.val * tracelessOuter x x * U.valᵀ := by
  simpa only [tracelessOuter_self_eq_chargeQuadrupoleTensor] using
    chargeQuadrupoleTensor_rotate (fun _ : Unit => 1) (fun _ => x) U

private theorem exists_tracelessOuter_decomposition (Q : M) (hQ : Qᵀ = Q) (hT : Q.trace = 0) :
    ∃ (d : Fin 3 → ℝ) (v : Fin 3 → Spatial), (∀ i, v i ≠ 0) ∧
      Q = ∑ i, d i • tracelessOuter (v i) (v i) := by
  obtain ⟨W, d, _, hW, _⟩ := exists_proper_jointDiagonalization Q Q hQ hQ (Commute.refl Q)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let v (j : Fin 3) := toIsometry W (b j)
  have hSum : ∑ j, d j = 0 := by
    rw [hW, trace_orbit_tensor, Matrix.trace_diagonal] at hT
    exact hT
  have hDiag : Matrix.diagonal d = ∑ j, d j • tracelessOuter (b j) (b j) := by
    simp only [tracelessOuter_apply, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one,
      one_pow, smul_sub, Finset.sum_sub_distrib, sum_scaled_spatialOuter_basisFun, smul_smul, b]
    rw [← Finset.sum_smul, ← Finset.sum_mul, hSum, zero_mul, zero_smul, sub_zero]
  refine ⟨d, v, fun j => ?_, ?_⟩
  · have hNorm : ‖v j‖ = 1 := ((toIsometry W).norm_map (b j)).trans (b.norm_eq_one j)
    exact fun h => by simp [h] at hNorm
  · rw [hW, hDiag]
    simp only [v, tracelessOuter_rotate, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

private def zeroEigenfunction {eigenvalue : ℝ} (f : Frames → ℝ) (h : ∀ U, f U = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue f := by
  have hf : f = fun _ => 0 := funext h
  subst f
  exact ⟨0, 0, continuous_const, fun _ => continuous_const, fun _ => continuous_const,
    fun _ _ => hasDerivAt_const (0 : ℝ) (0 : ℝ), fun _ _ => hasDerivAt_const (0 : ℝ) (0 : ℝ),
    fun _ => by simp⟩

private def dipoleRankOne_flowEigenfunction (L : Spatial →L[ℝ] M →L[ℝ] ℝ)
    (d v : Spatial) (hv : v ≠ 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (fun U : Frames => L (toIsometry U.1 d)
        (tracelessOuter (toIsometry U.2 v) (toIsometry U.2 v))) := by
  by_cases hd : d = 0
  · exact zeroEigenfunction _ (fun U => by simp [hd])
  let F (p : Spatial × Spatial) := L p.1 (tracelessOuter p.2 p.2)
  have hQ : ContDiff ℝ 2 (fun p : Spatial × Spatial => tracelessOuter p.2 p.2) :=
    tracelessOuter.isBoundedBilinearMap.contDiff.comp (contDiff_snd.prodMk contDiff_snd)
  have hF : ContDiff ℝ 2 F := L.isBoundedBilinearMap.contDiff.comp (contDiff_fst.prodMk hQ)
  have h := biharmonicDirectional_flowEigenfunction (n := 1) (m := 2) F hF
    (fun x y t _ => by simp [F])
    (fun x y t _ => by simp [F, pow_two, smul_smul])
    (fun x y => trace_hessian_linear (L.flip (tracelessOuter y y)) x)
    (fun x y => trace_hessian_diagonal_bilinear (L x) y) d v hd hv
  convert h using 1
  norm_num

private def rankOneDipole_flowEigenfunction (L : M →L[ℝ] Spatial →L[ℝ] ℝ)
    (v d : Spatial) (hv : v ≠ 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (fun U : Frames => L (tracelessOuter (toIsometry U.1 v) (toIsometry U.1 v))
        (toIsometry U.2 d)) := by
  by_cases hd : d = 0
  · exact zeroEigenfunction _ (fun U => by simp [hd])
  let F (p : Spatial × Spatial) := L (tracelessOuter p.1 p.1) p.2
  have hQ : ContDiff ℝ 2 (fun p : Spatial × Spatial => tracelessOuter p.1 p.1) :=
    tracelessOuter.isBoundedBilinearMap.contDiff.comp (contDiff_fst.prodMk contDiff_fst)
  have hF : ContDiff ℝ 2 F := L.isBoundedBilinearMap.contDiff.comp (hQ.prodMk contDiff_snd)
  have h := biharmonicDirectional_flowEigenfunction (n := 2) (m := 1) F hF
    (fun x y t _ => by simp [F, pow_two, smul_smul])
    (fun x y t _ => by simp [F])
    (fun x y => trace_hessian_diagonal_bilinear (L.flip y) x)
    (fun x y => trace_hessian_linear (L (tracelessOuter x x)) y) v d hv hd
  convert h using 1
  norm_num

/-- Joint angular eigenvalue for a left dipole and a right traceless quadrupole. -/
def dipoleQuadrupole_flowEigenfunction (L : Spatial →L[ℝ] M →L[ℝ] ℝ)
    (d : Spatial) (Q : M) (hQ : Qᵀ = Q) (hT : Q.trace = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (fun U : Frames => L (toIsometry U.1 d) (U.2.val * Q * U.2.valᵀ)) := by
  let h := exists_tracelessOuter_decomposition Q hQ hT
  let c := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  have hv : ∀ j, v j ≠ 0 := (Classical.choose_spec (Classical.choose_spec h)).1
  have hQ' : Q = ∑ j, c j • tracelessOuter (v j) (v j) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  have hEq : (fun U : Frames => L (toIsometry U.1 d) (U.2.val * Q * U.2.valᵀ)) =
      fun U => ∑ j : Fin 3, (c j • L) (toIsometry U.1 d)
        (tracelessOuter (toIsometry U.2 (v j)) (toIsometry U.2 (v j))) := by
    funext U
    rw [hQ']
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
      map_smul, ContinuousLinearMap.smul_apply, tracelessOuter_rotate]
  rw [hEq]
  exact AngularFlowEigenfunction.sum fun j => dipoleRankOne_flowEigenfunction (c j • L) d (v j) (hv j)

/-- Joint angular eigenvalue for a left traceless quadrupole and a right dipole. -/
def quadrupoleDipole_flowEigenfunction (L : M →L[ℝ] Spatial →L[ℝ] ℝ)
    (Q : M) (d : Spatial) (hQ : Qᵀ = Q) (hT : Q.trace = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (fun U : Frames => L (U.1.val * Q * U.1.valᵀ) (toIsometry U.2 d)) := by
  let h := exists_tracelessOuter_decomposition Q hQ hT
  let c := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  have hv : ∀ j, v j ≠ 0 := (Classical.choose_spec (Classical.choose_spec h)).1
  have hQ' : Q = ∑ j, c j • tracelessOuter (v j) (v j) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  have hEq : (fun U : Frames => L (U.1.val * Q * U.1.valᵀ) (toIsometry U.2 d)) =
      fun U => ∑ j : Fin 3, (c j • L) (tracelessOuter (toIsometry U.1 (v j)) (toIsometry U.1 (v j)))
        (toIsometry U.2 d) := by
    funext U
    rw [hQ']
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum,
      map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, tracelessOuter_rotate]
  rw [hEq]
  exact AngularFlowEigenfunction.sum fun j => rankOneDipole_flowEigenfunction (c j • L) (v j) d (hv j)

end SpatialSO3

end Isomerization
