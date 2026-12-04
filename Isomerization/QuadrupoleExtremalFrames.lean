import Isomerization.QuadrupoleExteriorFrames
import Isomerization.ExteriorSphericalExtrema
import Isomerization.SpatialHessianDetSign
import Isomerization.ExteriorHessianHarmonicity

open Set
open scoped Matrix InnerProductSpace

noncomputable section
namespace Isomerization.SpatialSO3

/-- For a smooth negatively homogeneous potential taking both signs on the
sphere, a positive maximum and a negative minimum give opposite signs of
the actual spatial Hessian determinant. -/
theorem exists_exteriorHessian_det_signs (f : Spatial → ℝ) (k : ℝ) (hk : k < 0)
    (hf : ∀ x ≠ 0, ContDiffAt ℝ 2 f x)
    (hEuler : ∀ x ≠ 0, fderiv ℝ f x x = k * f x)
    (yn yp : UnitSpatialSphere) (hyn : f yn.val < 0) (hyp : 0 < f yp.val) :
    ∃ zneg zpos : UnitSpatialSphere,
      (spatialHessianMatrix f zneg.val).det < 0 ∧ 0 < (spatialHessianMatrix f zpos.val).det := by
  have hNorm (z : UnitSpatialSphere) : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hNe (z : UnitSpatialSphere) : z.val ≠ 0 :=
    norm_ne_zero_iff.mp ((hNorm z).symm ▸ one_ne_zero)
  have hCont : Continuous (fun z : UnitSpatialSphere => f z.val) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (hf z.val (hNe z)).continuousAt.comp continuous_subtype_val.continuousAt
  letI : CompactSpace UnitSpatialSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Spatial) 1)
  obtain ⟨zmin, _, hMin⟩ := isCompact_univ.exists_isMinOn ⟨yn, mem_univ _⟩ hCont.continuousOn
  obtain ⟨zmax, _, hMax⟩ := isCompact_univ.exists_isMaxOn ⟨yp, mem_univ _⟩ hCont.continuousOn
  have hMax' (y : Spatial) (hy : ‖y‖ = 1) : f y ≤ f zmax.val :=
    hMax (mem_univ (⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩ : UnitSpatialSphere))
  have hMin' (y : Spatial) (hy : ‖y‖ = 1) : f zmin.val ≤ f y :=
    hMin (mem_univ (⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy⟩ : UnitSpatialSphere))
  have hPos := exterior_hessian_signs_at_sphericalMaximum (hNorm zmax) hk
    (hyp.trans_le (hMax (mem_univ yp))) hf hEuler hMax'
  have hNeg := exterior_hessian_signs_at_sphericalMinimum (hNorm zmin) hk
    ((hMin (mem_univ yn)).trans_lt hyn) hf hEuler hMin'
  refine ⟨zmin, zmax, ?_, ?_⟩
  · exact det_spatialHessianMatrix_neg_of_radial_tangent zmin (hf zmin.val (hNe zmin))
      hNeg.1 (fun v hv => (hNeg.2 v hv).2.1) (fun v hv' hv => (hNeg.2 v hv).2.2 hv')
  · exact det_spatialHessianMatrix_pos_of_radial_tangent zmax (hf zmax.val (hNe zmax))
      hPos.1 (fun v hv => (hPos.2 v hv).2.1) (fun v hv' hv => (hPos.2 v hv).2.2 hv')

/-- Strict attractive quadrupole frames for an actual negatively homogeneous
exterior potential. Its change of sign on the sphere supplies the two
Hessian signatures, including in the repeated-eigenvalue case. -/
theorem isPathConnected_quadrupole_exteriorFrames_of_extrema (axis₀ : UnitSpatialSphere)
    (f : Spatial → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) (hk : k < 0)
    (hf : ∀ x ≠ 0, ContDiffAt ℝ 2 f x)
    (hEuler : ∀ x ≠ 0, fderiv ℝ f x x = k * f x)
    (hZeros : {z : UnitSpatialSphere | fderiv ℝ (fderiv ℝ f) z.val = 0}.Countable)
    (hTrace : ∀ z : UnitSpatialSphere, (spatialHessianMatrix f z.val).trace = 0)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (yn yp : UnitSpatialSphere) (hyn : f yn.val < 0) (hyp : 0 < f yp.val) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix f z.val) p.1) Q p.2 < 0} := by
  obtain ⟨zneg, zpos, hNeg, hPos⟩ := exists_exteriorHessian_det_signs f k hk hf hEuler yn yp hyn hyp
  exact isPathConnected_quadrupole_exteriorFrames_of_signs axis₀ f Q hf hZeros hTrace
    hQ hQt hQn zneg zpos hNeg hPos

/-- Use harmonicity of the interior potential to obtain harmonicity of its
negatively homogeneous exterior extension in the quadrupole frame theorem. -/
theorem isPathConnected_quadrupole_exteriorHomogeneousPotential (axis₀ : UnitSpatialSphere)
    (n : ℕ) (P : Spatial → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : ContDiff ℝ 2 P)
    (hHom : ∀ (y : Spatial) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    (hTrace : ∀ z : UnitSpatialSphere, (spatialHessianMatrix P z.val).trace = 0)
    (hZeros : {z : UnitSpatialSphere |
      fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential n P)) z.val = 0}.Countable)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (yn yp : UnitSpatialSphere) (hyn : P yn.val < 0) (hyp : 0 < P yp.val) :
    let F := exteriorHomogeneousPotential n P
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1) Q p.2 < 0} := by
  let F := exteriorHomogeneousPotential n P
  let k : ℤ := -((n : ℤ) + 1)
  have hk : (k : ℝ) < 0 := by
    simp only [k, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_lt_zero]
    positivity
  have hSmooth (x : Spatial) (hx : x ≠ 0) : ContDiffAt ℝ 2 F x := by
    let l : ℤ := -(2 * (n : ℤ) + 1)
    have hRadial : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (l : ℝ)) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hRadial' : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ l) x := by
      simpa only [Real.rpow_intCast] using hRadial
    exact hRadial'.mul hP.contDiffAt
  have hNorm (z : UnitSpatialSphere) : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hEuler (x : Spatial) (hx : x ≠ 0) : fderiv ℝ F x x = (k : ℝ) * F x :=
    euler_fderiv_of_zpow_homogeneous ((hSmooth x hx).differentiableAt (by norm_num))
      (fun _ ht => exteriorHomogeneousPotential_smul n hHom x ht)
  have hExtTrace (z : UnitSpatialSphere) : (spatialHessianMatrix F z.val).trace = 0 :=
    trace_spatialHessianMatrix_exteriorHomogeneousPotential_unit n (hNorm z) hHom
      hP.contDiffAt (hTrace z)
  have hUnit (z : UnitSpatialSphere) : F z.val = P z.val := by
    simp only [F, exteriorHomogeneousPotential, hNorm z, one_zpow, one_mul]
  exact isPathConnected_quadrupole_exteriorFrames_of_extrema axis₀ F Q (k : ℝ) hk
    hSmooth hEuler hZeros hExtTrace hQ hQt hQn yn yp
    ((hUnit yn).symm ▸ hyn) ((hUnit yp).symm ▸ hyp)

end Isomerization.SpatialSO3
