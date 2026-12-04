import Isomerization.QuadrupoleMultipole22
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The rank-one matrix of two spatial vectors in the standard orthonormal basis. -/
def spatialOuter (x y : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (WithLp.ofLp x) (WithLp.ofLp y)

private theorem spatial_dot (x y : Spatial) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

@[simp] theorem trace_spatialOuter (x y : Spatial) : (spatialOuter x y).trace = ⟪x, y⟫_ℝ := by
  rw [spatialOuter, Matrix.trace_vecMulVec, spatial_dot]

private theorem trace_spatialOuter_mul (x y z : Spatial) :
    Matrix.trace (spatialOuter x y * spatialOuter z z) = ⟪y, z⟫_ℝ * ⟪x, z⟫_ℝ := by
  unfold spatialOuter
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, spatial_dot, spatial_dot,
    smul_eq_mul]

/-- The matrix acting on the second moment of the target, for one source
rank-one second moment. Its trace vanishes when the separation axis is unit. -/
def coulombQuadrupoleSourceTensor (e x : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((210 * ⟪e, x⟫_ℝ ^ 2 - 30 * ‖x‖ ^ 2) / 8) • spatialOuter e e +
    ((-30 * ⟪e, x⟫_ℝ ^ 2 + 6 * ‖x‖ ^ 2) / 8) • 1 -
    ((60 * ⟪e, x⟫_ℝ) / 8) • (spatialOuter x e + spatialOuter e x) +
    (12 / 8 : ℝ) • spatialOuter x x

theorem trace_coulombQuadrupoleSourceTensor (e x : Spatial) (he : ‖e‖ = 1) :
    Matrix.trace (coulombQuadrupoleSourceTensor e x) = 0 := by
  simp only [coulombQuadrupoleSourceTensor, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    trace_spatialOuter, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, real_inner_self_eq_norm_sq,
    real_inner_comm x e, he, one_pow]
  push_cast
  ring

/-- The exact bidegree (2,2) polynomial is a trace pairing. -/
theorem coulombQuadrupolePairKernel_eq_trace (e x y : Spatial) :
    coulombQuadrupolePairKernel e x y =
      Matrix.trace (coulombQuadrupoleSourceTensor e x * spatialOuter y y) := by
  simp only [coulombQuadrupolePairKernel, coulombQuadrupoleSourceTensor, add_mul, sub_mul,
    smul_mul_assoc, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    one_mul, trace_spatialOuter, trace_spatialOuter_mul, real_inner_self_eq_norm_sq]
  ring

/-- The physical traceless second moment of a finite signed charge list. -/
def chargeQuadrupoleTensor {κ : Type*} [Fintype κ] (r : κ → ℝ) (y : κ → Spatial) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let M := ∑ j, r j • spatialOuter (y j) (y j)
  M - (M.trace / 3) • 1

/-- In a unit separation direction one may use the traceless target moment
in the trace pairing for the full bidegree (2,2) charge sum. -/
theorem chargeCrossSum_quadrupolePairKernel_eq_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ) (r : κ → ℝ)
    (x : ι → Spatial) (y : κ → Spatial) (e : Spatial) (he : ‖e‖ = 1) :
    chargeCrossSum q r (fun i j => coulombQuadrupolePairKernel e (x i) (y j)) =
      Matrix.trace ((∑ i, q i • coulombQuadrupoleSourceTensor e (x i)) * chargeQuadrupoleTensor r y) := by
  let S := ∑ i, q i • coulombQuadrupoleSourceTensor e (x i)
  let M := ∑ j, r j • spatialOuter (y j) (y j)
  have hTrace : Matrix.trace S = 0 := by
    simp only [S, Matrix.trace_sum, Matrix.trace_smul, trace_coulombQuadrupoleSourceTensor e _ he,
      smul_zero, Finset.sum_const_zero]
  have hMain : chargeCrossSum q r (fun i j => coulombQuadrupolePairKernel e (x i) (y j)) =
      Matrix.trace (S * M) := by
    simp only [chargeCrossSum, coulombQuadrupolePairKernel_eq_trace, S, M, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [hMain]
  change Matrix.trace (S * M) = Matrix.trace (S * (M - (M.trace / 3) • 1))
  rw [mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul, hTrace, smul_zero, sub_zero]

end Isomerization
