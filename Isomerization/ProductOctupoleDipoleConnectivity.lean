import Isomerization.CoulombOctupolePolynomial
import Isomerization.HarmonicSingularDirections
import Isomerization.QuadrupoleExactDegreeThree

open InnerProductSpace Set
open scoped BigOperators Gradient InnerProductSpace Matrix

noncomputable section
namespace Isomerization

private theorem fderiv_rankOneOctupole_apply (a x v : Spatial) :
    fderiv ℝ (rankOneOctupolePolynomial a) x v =
      ((15 * ⟪a, x⟫_ℝ ^ 2 - 3 * ‖a‖ ^ 2 * ‖x‖ ^ 2) * ⟪a, v⟫_ℝ -
        6 * ‖a‖ ^ 2 * ⟪a, x⟫_ℝ * ⟪x, v⟫_ℝ) / 2 := by
  have hLin : HasFDerivAt (fun z : Spatial => ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hNorm := (hasFDerivAt_id x).norm_sq
  have h := (((hLin.pow 3).const_mul (5 : ℝ)).sub
    ((hNorm.fun_mul hLin).const_mul (3 * ‖a‖ ^ 2))).const_mul (1 / 2 : ℝ)
  change HasFDerivAt (rankOneOctupolePolynomial a) _ x at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem differentiableAt_exteriorRankOneOctupole (a e : Spatial) (he : e ≠ 0) :
    DifferentiableAt ℝ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) e := by
  have hR : ContDiffAt ℝ 1 (fun z : Spatial => ‖z‖ ^ ((-7 : ℤ) : ℝ)) e :=
    (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
  have hR' : DifferentiableAt ℝ (fun z : Spatial => ‖z‖ ^ (-7 : ℤ)) e := by
    simpa only [Real.rpow_intCast] using hR.differentiableAt le_rfl
  exact hR'.mul ((contDiff_rankOneOctupolePolynomial a).differentiable (by norm_num) e)

private theorem fderiv_exteriorRankOneOctupole_apply (a e v : Spatial) (he : ‖e‖ = 1) :
    fderiv ℝ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) e v =
      ⟪coulombQuarticDipoleFactor e a, v⟫_ℝ := by
  let P := rankOneOctupolePolynomial a
  let R (z : Spatial) := ‖z‖ ^ (-7 : ℤ)
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hR : DifferentiableAt ℝ R e := by
    have h : ContDiffAt ℝ 1 (fun z : Spatial => ‖z‖ ^ ((-7 : ℤ) : ℝ)) e :=
      (contDiffAt_norm ℝ he₀).rpow_const_of_ne (norm_ne_zero_iff.mpr he₀)
    simpa only [R, Real.rpow_intCast] using h.differentiableAt le_rfl
  change fderiv ℝ (fun z => R z * P z) e v = _
  rw [((hR.hasFDerivAt).fun_mul ((contDiff_rankOneOctupolePolynomial a).differentiable
    (by norm_num) e).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, R,
    fderiv_norm_zpow_unit (-7) he, innerSL_apply, fderiv_rankOneOctupole_apply, he, one_zpow,
    one_pow, rankOneOctupolePolynomial, coulombQuarticDipoleFactor, inner_add_left, real_inner_smul_left]
  rw [real_inner_comm e a]
  push_cast
  ring

/-- The exact quartic mixed Coulomb factor is the gradient of the exterior
octupole potential of the source charge list at a unit direction. -/
theorem gradient_exteriorChargeOctupole_eq_quarticDipoleFactor {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (e : Spatial) (he : ‖e‖ = 1) :
    ∇ (exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x)) e =
      ∑ i, q i • coulombQuarticDipoleFactor e (x i) := by
  let F (i : ι) := exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (x i))
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hF (i : ι) : DifferentiableAt ℝ (F i) e := differentiableAt_exteriorRankOneOctupole (x i) e he₀
  have hDef : exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x) =
      fun y => ∑ i, q i * F i y := by
    funext y
    simp only [F, exteriorHomogeneousPotential, chargeOctupolarPolynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  apply (toDual ℝ Spatial).injective
  ext v
  rw [hDef, gradient, LinearIsometryEquiv.apply_symm_apply,
    fderiv_fun_sum (fun i _ => (hF i).const_mul (q i))]
  simp only [ContinuousLinearMap.sum_apply, toDual_apply, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [((hF i).hasFDerivAt.const_mul (q i)).fderiv, ContinuousLinearMap.smul_apply,
    smul_eq_mul, fderiv_exteriorRankOneOctupole_apply _ _ _ he]

private def cubicCoordinateProduct (i j k : Fin 3) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Spatial) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 3) ℝ).compContinuousLinearMap
    (fun l => EuclideanSpace.proj (𝕜 := ℝ) (![i, j, k] l))

private def cubicDiagonalTensor (C : SpatialSymmetricCubic) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Spatial) ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, C.slice i j k • cubicCoordinateProduct i j k

private theorem cubicDiagonalTensor_eval (C : SpatialSymmetricCubic) (x : Spatial) :
    cubicDiagonalTensor C (fun _ => x) = C.polynomial x := by
  have hEval (i j k : Fin 3) : cubicCoordinateProduct i j k (fun _ => x) = x i * x j * x k := by
    change (∏ l : Fin 3, x (![i, j, k] l)) = _
    rw [Fin.prod_univ_three]
    rfl
  simp only [cubicDiagonalTensor, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smul_apply, hEval, smul_eq_mul]
  simp only [Fin.sum_univ_three, SpatialSymmetricCubic.polynomial, SpatialSymmetricCubic.slicePolynomial,
    spatialQuadratic, C.slice_symm _ 1 0, C.slice_symm _ 2 0, C.slice_symm _ 2 1]
  ring

namespace SpatialSO3

/-- The actual `(3,1)` product coefficient of a nonzero octupole and a dipole
has a path-connected negative set of labelled proper rotations. -/
theorem isPathConnected_productOctupoleDipole_negative {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (e ν : UnitSpatialSphere)
    (hNonzero : (chargeOctupoleTensor q x).Nonzero) :
    IsPathConnected {U : SpatialSO3 × SpatialSO3 |
      ⟪∑ i, q i • coulombQuarticDipoleFactor e.val (toIsometry U.1 (x i)), toIsometry U.2 ν.val⟫_ℝ < 0} := by
  let C := chargeOctupoleTensor q x
  let A := cubicDiagonalTensor C
  have hPoly : (fun y : Spatial => A (fun _ => y)) = C.polynomial := funext (cubicDiagonalTensor_eval C)
  have hCharge : (fun y : Spatial => A (fun _ => y)) = chargeOctupolarPolynomial q x :=
    hPoly.trans (chargeOctupoleTensor_polynomial q x)
  have hN : (fun y : Spatial => A (fun _ => y)) ≠ 0 := hPoly ▸ C.polynomial_ne_zero hNonzero
  have hTrace (y : Spatial) : (spatialHessianMatrix (fun z : Spatial => A (fun _ => z)) y).trace = 0 := by
    rw [hPoly]
    exact C.trace_spatialHessianMatrix_polynomial (chargeOctupoleTensor_tracefree q x) y
  have hPath := isPathConnected_dipoleFrames_exteriorHarmonicTensor A hN hTrace e ν
  rw [hCharge] at hPath
  have hRotate (U : SpatialSO3) :
      toIsometry U (∇ (exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x)) (axis e U⁻¹).val) =
        ∑ i, q i • coulombQuarticDipoleFactor e.val (toIsometry U (x i)) := by
    have hUnit : ‖(axis e U⁻¹).val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (axis e U⁻¹).property
    have hAxis : toIsometry U (axis e U⁻¹).val = e.val := congrArg Subtype.val <| calc
      axis (axis e U⁻¹) U = axis e (U * U⁻¹) := (axis_mul e U U⁻¹).symm
      _ = e := by rw [mul_inv_cancel, axis_one]
    rw [gradient_exteriorChargeOctupole_eq_quarticDipoleFactor q x _ hUnit, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hI := (toIsometry U).inner_map_map (axis e U⁻¹).val (x i)
    rw [hAxis] at hI
    simp only [coulombQuarticDipoleFactor, map_smul, map_add, hAxis, ← hI, (toIsometry U).norm_map]
  simpa only [hRotate] using hPath

end SpatialSO3

end Isomerization
