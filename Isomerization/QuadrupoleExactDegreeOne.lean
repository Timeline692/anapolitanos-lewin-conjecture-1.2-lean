import Isomerization.QuadrupoleExtremalFrames
import Isomerization.ExteriorHessianHarmonicity

open Set
open scoped Matrix InnerProductSpace

noncomputable section
namespace Isomerization

/-- A nonzero dipole exterior potential has nonzero Hessian away from the origin. -/
theorem exterior_dipoleHessian_ne_zero {a x : Spatial} (ha : a ≠ 0) (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential 1 (fun y => ⟪a, y⟫_ℝ))) x ≠ 0 := by
  intro hZero
  have hHom (y : Spatial) (t : ℝ) (_ : 0 < t) : ⟪a, t • y⟫_ℝ = t ^ 1 * ⟪a, y⟫_ℝ := by
    rw [real_inner_smul_right, pow_one]
  have hSmooth : ContDiff ℝ 2 (fun y : Spatial => ⟪a, y⟫_ℝ) :=
    (innerSL ℝ a).contDiff
  have hDerivative := (polynomial_zero_jet_of_exteriorHessian_zero 1 hx hHom
    (fun y _ => hSmooth.contDiffAt (x := y)) hZero).2.1
  rw [show fderiv ℝ (fun y : Spatial => ⟪a, y⟫_ℝ) x = innerSL ℝ a from
    (innerSL ℝ a).hasFDerivAt.fderiv] at hDerivative
  have hSelf : ⟪a, a⟫_ℝ = 0 :=
    congrArg (fun L : Spatial →L[ℝ] ℝ => L a) hDerivative
  exact ha (inner_self_eq_zero.mp hSelf)

namespace SpatialSO3

/-- A nonzero dipole source and any nonzero symmetric traceless quadrupole
target have a path-connected strict attractive region of labelled frames. -/
theorem isPathConnected_quadrupoleFrames_exteriorDipole (axis₀ : UnitSpatialSphere)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    {a : Spatial} (ha : a ≠ 0) :
    let F := exteriorHomogeneousPotential 1 (fun y => ⟪a, y⟫_ℝ)
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1)
        Q p.2 < 0} := by
  let P : Spatial →L[ℝ] ℝ := innerSL ℝ a
  let F := exteriorHomogeneousPotential 1 P
  have hHom (y : Spatial) (t : ℝ) (_ : 0 < t) : P (t • y) = t ^ 1 * P y := by
    rw [map_smul, pow_one, smul_eq_mul]
  have hSmooth (x : Spatial) (hx : x ≠ 0) : ContDiffAt ℝ 2 F x := by
    have hRadial : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ((-3 : ℤ) : ℝ)) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hRadial' : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (-3 : ℤ)) x := by
      simpa only [Real.rpow_intCast] using hRadial
    exact hRadial'.mul P.contDiff.contDiffAt
  have hEuler (y : Spatial) (hy : y ≠ 0) : fderiv ℝ F y y = -2 * F y := by
    have h := euler_fderiv_of_zpow_homogeneous ((hSmooth y hy).differentiableAt (by norm_num))
      (fun t ht => exteriorHomogeneousPotential_smul 1 hHom y ht)
    norm_num at h ⊢
    exact h
  have hNorm (z : UnitSpatialSphere) : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hZeros : {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ F) z.val = 0}.Countable := by
    apply countable_empty.mono
    intro z hz
    have hz₀ : z.val ≠ 0 := norm_ne_zero_iff.mp ((hNorm z).trans_ne one_ne_zero)
    exact (exterior_dipoleHessian_ne_zero ha hz₀ hz).elim
  have hTr (z : UnitSpatialSphere) : (spatialHessianMatrix F z.val).trace = 0 := by
    apply trace_spatialHessianMatrix_exteriorHomogeneousPotential_unit 1 (hNorm z) hHom
      P.contDiff.contDiffAt
    have hDeriv : fderiv ℝ P = fun _ => P := funext fun _ => P.hasFDerivAt.fderiv
    simp only [spatialHessianMatrix, hDeriv, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      Matrix.trace, Matrix.diag_apply, Finset.sum_const_zero]
  let y := ‖a‖⁻¹ • a
  have hy : ‖y‖ = 1 := by
    change ‖‖a‖⁻¹ • a‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  let yp : UnitSpatialSphere := ⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩
  let yn : UnitSpatialSphere := ⟨-y, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using hy⟩
  have hY : 0 < P y := by
    change 0 < ⟪a, ‖a‖⁻¹ • a⟫_ℝ
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr ha))
  have hP (z : UnitSpatialSphere) : F z.val = P z.val := by
    simp only [F, exteriorHomogeneousPotential, hNorm z, one_zpow, one_mul]
  have hPos : 0 < F yp.val := (hP yp).symm ▸ hY
  have hNeg : F yn.val < 0 := by
    rw [hP yn]
    change P (-y) < 0
    rw [map_neg]
    exact neg_lt_zero.mpr hY
  exact isPathConnected_quadrupole_exteriorFrames_of_extrema axis₀ F Q (-2) (by norm_num)
    hSmooth hEuler hZeros hTr hQ hQt hQn yn yp hNeg hPos

end SpatialSO3
end Isomerization
