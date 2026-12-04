import Isomerization.CoulombQuadrupoleTrace
import Isomerization.QuadrupoleBodyFrames
import Isomerization.SpatialHessianMatrix

open scoped BigOperators Matrix InnerProductSpace

noncomputable section
namespace Isomerization.SpatialSO3

theorem chargeDipole_rotate {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (U : SpatialSO3) :
    chargeDipole q (fun i => toIsometry U (x i)) = toIsometry U (chargeDipole q x) := by
  simp only [chargeDipole, map_sum, map_smul]

private theorem spatialOuter_rotate (U : SpatialSO3) (x y : Spatial) :
    spatialOuter (toIsometry U x) (toIsometry U y) = U.val * spatialOuter x y * U.valᵀ := by
  change Matrix.vecMulVec (U.val *ᵥ WithLp.ofLp x) (U.val *ᵥ WithLp.ofLp y) = _
  rw [spatialOuter, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  simp only [Matrix.vecMul_transpose]

/-- The physical traceless second moment transforms by orthogonal
conjugation, including its isotropic subtraction. -/
theorem chargeQuadrupoleTensor_rotate {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (U : SpatialSO3) :
    chargeQuadrupoleTensor q (fun i => toIsometry U (x i)) =
      U.val * chargeQuadrupoleTensor q x * U.valᵀ := by
  let M := ∑ i, q i • spatialOuter (x i) (x i)
  have hM : (∑ i, q i • spatialOuter (toIsometry U (x i)) (toIsometry U (x i))) =
      U.val * M * U.valᵀ := by
    simp only [M, spatialOuter_rotate, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hOrth : U.val * U.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp U.property).1
  unfold chargeQuadrupoleTensor
  rw [hM]
  change (U.val * M * U.valᵀ) - ((U.val * M * U.valᵀ).trace / 3) • 1 =
    U.val * (M - (M.trace / 3) • 1) * U.valᵀ
  rw [trace_orbit_tensor, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hOrth]

theorem transpose_chargeQuadrupoleTensor {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) :
    (chargeQuadrupoleTensor q x)ᵀ = chargeQuadrupoleTensor q x := by
  have hOuter (v : Spatial) : (spatialOuter v v)ᵀ = spatialOuter v v := by
    ext i j
    simp only [spatialOuter, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  simp only [chargeQuadrupoleTensor, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_sum, hOuter, Matrix.transpose_one]

theorem trace_chargeQuadrupoleTensor {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) : (chargeQuadrupoleTensor q x).trace = 0 := by
  simp only [chargeQuadrupoleTensor, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Freeze the source body frame by rotating the separation direction and
the target relative to it. This preserves each homogeneous coefficient. -/
theorem chargeCrossSum_multipole_in_sourceFrame {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (U V : SpatialSO3) (k : Fin 6) :
    chargeCrossSum q r (fun i j =>
      coulombMultipoleCoeff axis₀.val (toIsometry V (y j) - toIsometry U (x i)) k) =
    chargeCrossSum q r (fun i j =>
      coulombMultipoleCoeff (axis axis₀ U⁻¹).val (toIsometry (U⁻¹ * V) (y j) - x i) k) := by
  have hRotate (e w : Spatial) :
      coulombMultipoleCoeff (toIsometry U⁻¹ e) (toIsometry U⁻¹ w) k =
        coulombMultipoleCoeff e w k := by
    rw [coulombMultipoleCoeff, coulombMultipoleCoeff, (toIsometry U⁻¹).inner_map_map,
      (toIsometry U⁻¹).norm_map]
  have hLeft (v : Spatial) : toIsometry U⁻¹ (toIsometry V v) = toIsometry (U⁻¹ * V) v := by
    change (toIsometry U⁻¹ * toIsometry V) v = _
    rw [toIsometry_mul]
  have hRight (v : Spatial) : toIsometry U⁻¹ (toIsometry U v) = v := by
    change (toIsometry U⁻¹ * toIsometry U) v = v
    rw [← toIsometry_mul, inv_mul_cancel, toIsometry_one]
    rfl
  unfold chargeCrossSum
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [← hRotate axis₀.val, map_sub, hLeft, hRight]
  rfl

/-- The trace pairing in the laboratory coordinates agrees with the
pairing in the source coordinates. -/
theorem traceOrbit_source_conjugate (H Q : Matrix (Fin 3) (Fin 3) ℝ) (U V : SpatialSO3) :
    traceOrbit (U.val * H * U.valᵀ) Q V = traceOrbit H Q (U⁻¹ * V) := by
  change Matrix.trace ((U.val * H * U.valᵀ) * (V.val * Q * V.valᵀ)) =
    Matrix.trace (H * ((U.valᵀ * V.val) * Q * (U.valᵀ * V.val)ᵀ))
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = Matrix.trace (U.val * (H * U.valᵀ * (V.val * Q * V.valᵀ))) := by
      congr 1
      noncomm_ring
    _ = _ := by
      rw [Matrix.trace_mul_comm]
      congr 1
      noncomm_ring

/-- A source-frame Hessian identity transfers strict attraction to the
actual laboratory-frame coefficient for two independent rotations. -/
theorem isPathConnected_chargeCrossSum_of_exteriorHessian
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (k : Fin 6) (F : Spatial → ℝ)
    (hCoefficient : ∀ (z : UnitSpatialSphere) (W : SpatialSO3),
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff z.val (toIsometry W (y j) - x i) k) =
      Matrix.trace (((1 / 2 : ℝ) • spatialHessianMatrix F z.val) *
        chargeQuadrupoleTensor r (fun j => toIsometry W (y j))))
    (hPath : IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1)
        (chargeQuadrupoleTensor r y) p.2 < 0}) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry p.2 (y j) - toIsometry p.1 (x i)) k) < 0} := by
  have hPairing (U V : SpatialSO3) :
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry V (y j) - toIsometry U (x i)) k) =
      (1 / 2 : ℝ) * traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) U)
        (chargeQuadrupoleTensor r y) V := by
    rw [chargeCrossSum_multipole_in_sourceFrame, hCoefficient, chargeQuadrupoleTensor_rotate,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    change (1 / 2 : ℝ) * traceOrbit (spatialHessianMatrix F (axis axis₀ U⁻¹).val)
      (chargeQuadrupoleTensor r y) (U⁻¹ * V) =
      (1 / 2 : ℝ) * traceOrbit (U.val * spatialHessianMatrix F (axis axis₀ U⁻¹).val * U.valᵀ)
        (chargeQuadrupoleTensor r y) V
    rw [traceOrbit_source_conjugate]
  convert hPath using 1
  ext p
  simp only [Set.mem_setOf_eq, hPairing]
  constructor <;> intro h <;> linarith only [h]

end Isomerization.SpatialSO3
