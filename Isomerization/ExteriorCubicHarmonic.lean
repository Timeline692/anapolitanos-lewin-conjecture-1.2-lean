import Isomerization.ExteriorQuadraticHarmonic
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped InnerProductSpace Matrix

noncomputable section
namespace Isomerization

/-- The ten independent entries of a symmetric cubic tensor in spatial coordinates. -/
structure SpatialSymmetricCubic where
  xxx : ℝ
  yyy : ℝ
  zzz : ℝ
  xxy : ℝ
  xxz : ℝ
  xyy : ℝ
  yyz : ℝ
  xzz : ℝ
  yzz : ℝ
  xyz : ℝ

namespace SpatialSymmetricCubic

/-- Contract the tensor against one standard coordinate vector. -/
def slice (C : SpatialSymmetricCubic) : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![C.xxx, C.xxy, C.xxz; C.xxy, C.xyy, C.xyz; C.xxz, C.xyz, C.xzz],
    !![C.xxy, C.xyy, C.xyz; C.xyy, C.yyy, C.yyz; C.xyz, C.yyz, C.yzz],
    !![C.xxz, C.xyz, C.xzz; C.xyz, C.yyz, C.yzz; C.xzz, C.yzz, C.zzz]]

/-- Trace-freeness of every contraction is the cubic harmonicity condition. -/
def Tracefree (C : SpatialSymmetricCubic) : Prop :=
  ∀ j, C.slice j 0 0 + C.slice j 1 1 + C.slice j 2 2 = 0

def Nonzero (C : SpatialSymmetricCubic) : Prop := ∃ j, C.slice j ≠ 0

theorem slice_symm (C : SpatialSymmetricCubic) (j a b : Fin 3) : C.slice j a b = C.slice j b a := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem slice_swap_first (C : SpatialSymmetricCubic) (j a b : Fin 3) : C.slice j a b = C.slice a j b := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

/-- The quadratic form of one symmetric slice. -/
def slicePolynomial (C : SpatialSymmetricCubic) (j : Fin 3) : Spatial → ℝ :=
  let B := C.slice j
  spatialQuadratic (B 0 0) (B 1 1) (B 2 2) (B 0 1) (B 0 2) (B 1 2)

/-- Full contraction of the tensor against three copies of the position. -/
def polynomial (C : SpatialSymmetricCubic) (x : Spatial) : ℝ :=
  x 0 * C.slicePolynomial 0 x + x 1 * C.slicePolynomial 1 x + x 2 * C.slicePolynomial 2 x

theorem polynomial_smul (C : SpatialSymmetricCubic) (x : Spatial) (t : ℝ) :
    C.polynomial (t • x) = t ^ 3 * C.polynomial x := by
  simp only [polynomial, PiLp.smul_apply, smul_eq_mul, slicePolynomial, spatialQuadratic_smul]
  ring

theorem contDiff_slicePolynomial (C : SpatialSymmetricCubic) (j : Fin 3) :
    ContDiff ℝ 2 (C.slicePolynomial j) := contDiff_spatialQuadratic ..

theorem contDiff_polynomial (C : SpatialSymmetricCubic) : ContDiff ℝ 2 C.polynomial := by
  have hCoord (j : Fin 3) : ContDiff ℝ 2 (fun x : Spatial => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (hCoord 0 |>.mul (C.contDiff_slicePolynomial 0)).add
    (hCoord 1 |>.mul (C.contDiff_slicePolynomial 1)) |>.add
    (hCoord 2 |>.mul (C.contDiff_slicePolynomial 2))

set_option maxHeartbeats 4000000 in
theorem fderiv_polynomial_apply (C : SpatialSymmetricCubic) (x y : Spatial) :
    fderiv ℝ C.polynomial x y =
      3 * (y 0 * C.slicePolynomial 0 x + y 1 * C.slicePolynomial 1 x + y 2 * C.slicePolynomial 2 x) := by
  have hCoord (j : Fin 3) : HasFDerivAt (fun p : Spatial => p j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)
  have hQ (j : Fin 3) : HasFDerivAt (C.slicePolynomial j) (fderiv ℝ (C.slicePolynomial j) x) x :=
    (C.contDiff_slicePolynomial j |>.differentiable (by norm_num) x).hasFDerivAt
  have h := ((hCoord 0 |>.fun_mul (hQ 0)).add (hCoord 1 |>.fun_mul (hQ 1))).add
    (hCoord 2 |>.fun_mul (hQ 2))
  change HasFDerivAt C.polynomial _ x at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply]
  unfold slicePolynomial
  simp only [fderiv_spatialQuadratic_apply, spatialQuadratic]
  simp [slice]
  ring

set_option maxHeartbeats 3800000 in
/-- The Hessian of a cubic, evaluated on a standard coordinate in its
second slot, is three times the first derivative of the matching slice. -/
theorem fderiv_fderiv_polynomial_apply_basis (C : SpatialSymmetricCubic) (x y : Spatial) (j : Fin 3) :
    fderiv ℝ (fderiv ℝ C.polynomial) x y (EuclideanSpace.single j 1) =
      3 * fderiv ℝ (C.slicePolynomial j) x y := by
  let e : Spatial := EuclideanSpace.single j 1
  have hDiff : DifferentiableAt ℝ (fderiv ℝ C.polynomial) x :=
    ((C.contDiff_polynomial.contDiffAt (x := x)).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hFun : (fun z => fderiv ℝ C.polynomial z e) = fun z => 3 * C.slicePolynomial j z := by
    funext z
    rw [C.fderiv_polynomial_apply]
    fin_cases j <;> norm_num [e, EuclideanSpace.single_apply, Fin.ext_iff]
    rfl
  have hEval := hDiff.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  rw [hFun] at hEval
  have hQuad := (C.contDiff_slicePolynomial j |>.differentiable (by norm_num) x).hasFDerivAt.const_mul 3
  have h := congrArg (fun L : Spatial →L[ℝ] ℝ => L y) (hEval.unique hQuad)
  simpa [e] using h

theorem fderiv_slice_eq_zero_of_hessian_zero {C : SpatialSymmetricCubic} {x : Spatial}
    (hHess : fderiv ℝ (fderiv ℝ C.polynomial) x = 0) (j : Fin 3) : fderiv ℝ (C.slicePolynomial j) x = 0 := by
  ext y
  have h := C.fderiv_fderiv_polynomial_apply_basis x y j
  simp only [hHess, ContinuousLinearMap.zero_apply] at h
  rw [ContinuousLinearMap.zero_apply]
  linarith only [h]

private theorem slice_coefficients_nonzero {C : SpatialSymmetricCubic} {j : Fin 3} (h : C.slice j ≠ 0) :
    ¬ (C.slice j 0 0 = 0 ∧ C.slice j 1 1 = 0 ∧ C.slice j 2 2 = 0 ∧
      C.slice j 0 1 = 0 ∧ C.slice j 0 2 = 0 ∧ C.slice j 1 2 = 0) := by
  rintro ⟨h00, h11, h22, h01, h02, h12⟩
  apply h
  ext a b
  change C.slice j a b = 0
  fin_cases a <;> fin_cases b <;>
    first | assumption | (rw [C.slice_symm j]; assumption)

/-- For a nonzero trace-free cubic tensor, all unit Hessian-zero points of
the cubic lie among the singular zeros of one nonzero quadratic slice. -/
theorem finite_sphere_polynomialHessianZeros {C : SpatialSymmetricCubic}
    (hTrace : C.Tracefree) (hNonzero : C.Nonzero) :
    Set.Finite {x : Spatial | ‖x‖ = 1 ∧ fderiv ℝ (fderiv ℝ C.polynomial) x = 0} := by
  obtain ⟨j, hj⟩ := hNonzero
  let Q := C.slicePolynomial j
  have hFinite : Set.Finite {x : Spatial | ‖x‖ = 1 ∧ Q x = 0 ∧
      ∀ y : Spatial, ⟪x, y⟫_ℝ = 0 → fderiv ℝ Q x y = 0} :=
    finite_spherical_singularZeros_spatialQuadratic (hTrace j) (slice_coefficients_nonzero hj)
  apply hFinite.subset
  rintro x ⟨hx, hHess⟩
  have hD : fderiv ℝ Q x = 0 := fderiv_slice_eq_zero_of_hessian_zero hHess j
  have hHom (t : ℝ) (_ : 0 < t) : Q (t • x) = t ^ (2 : ℤ) * Q x := by
    rw [show t ^ (2 : ℤ) = t ^ (2 : ℕ) from zpow_natCast t 2]
    exact spatialQuadratic_smul _ _ _ _ _ _ x t
  have hEuler := euler_fderiv_of_zpow_homogeneous
    ((C.contDiff_slicePolynomial j).differentiable (by norm_num) x) hHom
  have hVal : Q x = 0 := by
    change fderiv ℝ Q x x = ((2 : ℤ) : ℝ) * Q x at hEuler
    rw [hD, ContinuousLinearMap.zero_apply] at hEuler
    norm_num at hEuler
    linarith only [hEuler]
  exact ⟨hx, hVal, fun y _ => by rw [hD, ContinuousLinearMap.zero_apply]⟩

/-- The exterior potential of a nonzero harmonic cubic has only finitely
many Hessian-zero directions on the unit sphere. -/
theorem finite_sphere_exteriorHessianZeros {C : SpatialSymmetricCubic}
    (hTrace : C.Tracefree) (hNonzero : C.Nonzero) :
    Set.Finite {x : Spatial | ‖x‖ = 1 ∧
      fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential 3 C.polynomial)) x = 0} := by
  apply (finite_sphere_polynomialHessianZeros hTrace hNonzero).subset
  rintro x ⟨hx, hHess⟩
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  exact ⟨hx, (polynomial_zero_jet_of_exteriorHessian_zero 3 hx'
    (fun y t _ => C.polynomial_smul y t)
    (fun _ _ => C.contDiff_polynomial.contDiffAt) hHess).2.2⟩

/-- A nonzero symmetric cubic tensor has a nonzero diagonal contraction. -/
theorem polynomial_ne_zero {C : SpatialSymmetricCubic} (hNonzero : C.Nonzero) : C.polynomial ≠ 0 := by
  intro hP
  obtain ⟨j, hj⟩ := hNonzero
  let Q := C.slicePolynomial j
  have hDf : fderiv ℝ Q = 0 := funext fun x => fderiv_slice_eq_zero_of_hessian_zero
    (by rw [hP]; simp) j
  have hH : fderiv ℝ (fderiv ℝ Q) (0 : Spatial) = 0 := by rw [hDf]; simp
  exact spatialQuadratic_hessian_ne_zero 0 (slice_coefficients_nonzero hj) hH

/-- Odd homogeneity gives points of both signs on the direction sphere for
every nonzero cubic tensor. Trace-freeness is unnecessary for this step. -/
theorem polynomial_exists_positive_negative_on_sphere {C : SpatialSymmetricCubic} (hNonzero : C.Nonzero) :
    (∃ x : Spatial, ‖x‖ = 1 ∧ 0 < C.polynomial x) ∧
      (∃ x : Spatial, ‖x‖ = 1 ∧ C.polynomial x < 0) := by
  obtain ⟨z, hz⟩ : ∃ z, C.polynomial z ≠ 0 := by
    by_contra! h
    exact polynomial_ne_zero hNonzero (funext h)
  have hz₀ : z ≠ 0 := by
    intro h
    apply hz
    have hOrigin := C.polynomial_smul (0 : Spatial) 0
    simpa [h] using hOrigin
  let x := ‖z‖⁻¹ • z
  have hNorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz₀
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hNorm]
  have hx₀ : C.polynomial x ≠ 0 := by
    rw [show x = ‖z‖⁻¹ • z from rfl, C.polynomial_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hNorm)) hz
  have hOpposite : C.polynomial (-x) = -C.polynomial x := by
    rw [← neg_one_smul ℝ x, C.polynomial_smul]
    norm_num
  rcases lt_or_gt_of_ne hx₀ with h | h
  · exact ⟨⟨-x, (norm_neg x).trans hx, hOpposite.symm ▸ neg_pos.mpr h⟩, ⟨x, hx, h⟩⟩
  · exact ⟨⟨x, hx, h⟩, ⟨-x, (norm_neg x).trans hx, hOpposite.symm ▸ neg_lt_zero.mpr h⟩⟩

theorem exterior_exists_positive_negative_on_sphere {C : SpatialSymmetricCubic} (hNonzero : C.Nonzero) :
    let F := exteriorHomogeneousPotential 3 C.polynomial
    (∃ x : Spatial, ‖x‖ = 1 ∧ 0 < F x) ∧ (∃ x : Spatial, ‖x‖ = 1 ∧ F x < 0) := by
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := polynomial_exists_positive_negative_on_sphere hNonzero
  exact ⟨⟨x, hx, by simpa only [exteriorHomogeneousPotential, hx, one_zpow, one_mul] using hx'⟩,
    ⟨y, hy, by simpa only [exteriorHomogeneousPotential, hy, one_zpow, one_mul] using hy'⟩⟩

end SpatialSymmetricCubic
end Isomerization
