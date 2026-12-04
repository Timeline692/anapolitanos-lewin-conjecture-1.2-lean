import Isomerization.CoulombQuadrupoleHessian
import Isomerization.CoulombChargeRotations
import Isomerization.QuadrupoleExactDegreeTwo

open scoped BigOperators InnerProductSpace Matrix

noncomputable section
namespace Isomerization

private theorem chargeQuadrupoleTensor_entry {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (a b : Fin 3) :
    chargeQuadrupoleTensor q x a b =
      ∑ i, q i * (x i a * x i b - (‖x i‖ ^ 2 / 3) * (if a = b then 1 else 0)) := by
  let M := ∑ i, q i • spatialOuter (x i) (x i)
  let d : ℝ := if a = b then 1 else 0
  have hTrace : M.trace = ∑ i, q i * ‖x i‖ ^ 2 := by
    simp only [M, Matrix.trace_sum, Matrix.trace_smul, trace_spatialOuter, smul_eq_mul,
      real_inner_self_eq_norm_sq]
  have hDiag : ((M.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b =
      ∑ i, q i * ((‖x i‖ ^ 2 / 3) * d) := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hTrace]
    change ((∑ i, q i * ‖x i‖ ^ 2) / 3) * d = _
    rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (M - (M.trace / 3) • 1) a b = _
  rw [Matrix.sub_apply, hDiag]
  have hEntry : M a b = ∑ i, q i * (x i a * x i b) := by
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      spatialOuter, Matrix.vecMulVec_apply]
    rfl
  rw [hEntry, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change q i * (x i a * x i b) - q i * ((‖x i‖ ^ 2 / 3) * d) = _
  rw [mul_sub]

private theorem spatial_inner_eq_coords_quadratic (x y : Spatial) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = _
  ring

private theorem spatial_norm_sq_eq_coords_quadratic (x : Spatial) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, spatial_inner_eq_coords_quadratic]
  ring

/-- The source Coulomb quadrupole equals the quadratic form of its
normalized traceless second-moment matrix. -/
theorem chargeQuadrupolarPolynomial_eq_spatialQuadratic {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) :
    let Q := chargeQuadrupoleTensor q x
    chargeQuadrupolarPolynomial q x =
      spatialQuadratic ((3 / 2 : ℝ) * Q 0 0) ((3 / 2 : ℝ) * Q 1 1) ((3 / 2 : ℝ) * Q 2 2)
        ((3 / 2 : ℝ) * Q 0 1) ((3 / 2 : ℝ) * Q 0 2) ((3 / 2 : ℝ) * Q 1 2) := by
  dsimp only
  funext z
  simp only [chargeQuadrupolarPolynomial, spatialQuadratic, chargeQuadrupoleTensor_entry]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  norm_num [rankOneQuadrupolePolynomial, spatial_inner_eq_coords_quadratic,
    spatial_norm_sq_eq_coords_quadratic, Fin.ext_iff]
  ring

namespace SpatialSO3

/-- Two labelled charge quadrupoles have a path-connected strict attractive
trace region as soon as both body quadrupoles are nonzero. -/
theorem isPathConnected_quadrupoleFrames_exteriorChargeQuadrupole
    {ι κ : Type*} [Fintype ι] [Fintype κ] (axis₀ : UnitSpatialSphere)
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (hSource : chargeQuadrupoleTensor q x ≠ 0) (hTarget : chargeQuadrupoleTensor r y ≠ 0) :
    let F := exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x)
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1)
        (chargeQuadrupoleTensor r y) p.2 < 0} := by
  let S := chargeQuadrupoleTensor q x
  have hSym : Sᵀ = S := transpose_chargeQuadrupoleTensor q x
  have hTrace : S 0 0 + S 1 1 + S 2 2 = 0 := by
    have h := trace_chargeQuadrupoleTensor q x
    change (∑ i, S i i) = 0 at h
    simpa only [Fin.sum_univ_three] using h
  have hScaled (a b : Fin 3) (h : (3 / 2 : ℝ) * S a b = 0) : S a b = 0 :=
    (mul_eq_zero.mp h).resolve_left (by norm_num)
  dsimp only
  rw [chargeQuadrupolarPolynomial_eq_spatialQuadratic q x]
  apply isPathConnected_quadrupoleFrames_exteriorQuadratic axis₀ _
    (transpose_chargeQuadrupoleTensor r y) (trace_chargeQuadrupoleTensor r y) hTarget
  · change (3 / 2 : ℝ) * S 0 0 + (3 / 2 : ℝ) * S 1 1 + (3 / 2 : ℝ) * S 2 2 = 0
    rw [← mul_add, ← mul_add, hTrace, mul_zero]
  · change ¬ ((3 / 2 : ℝ) * S 0 0 = 0 ∧ (3 / 2 : ℝ) * S 1 1 = 0 ∧
      (3 / 2 : ℝ) * S 2 2 = 0 ∧ (3 / 2 : ℝ) * S 0 1 = 0 ∧
      (3 / 2 : ℝ) * S 0 2 = 0 ∧ (3 / 2 : ℝ) * S 1 2 = 0)
    rintro ⟨h00, h11, h22, h01, h02, h12⟩
    have h0 := hScaled 0 0 h00
    have h1 := hScaled 1 1 h11
    have h2 := hScaled 2 2 h22
    have h3 := hScaled 0 1 h01
    have h4 := hScaled 0 2 h02
    have h5 := hScaled 1 2 h12
    apply hSource
    ext i j
    change S i j = 0
    fin_cases i <;> fin_cases j <;> first
      | assumption
      | (rw [← hSym, Matrix.transpose_apply]; assumption)

end SpatialSO3
end Isomerization
