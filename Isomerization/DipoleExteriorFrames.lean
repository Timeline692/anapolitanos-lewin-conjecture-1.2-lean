import Isomerization.SpatialSO3AttractiveFrames
import Isomerization.ExteriorQuadraticHarmonic
import Mathlib.Analysis.Calculus.Gradient.Basic

open Set InnerProductSpace
open scoped InnerProductSpace Gradient

noncomputable section
namespace Isomerization.SpatialSO3

private theorem spatialExterior_contDiffAt (n : ℕ) {P : Spatial → ℝ}
    (hP : ContDiff ℝ 2 P) {x : Spatial} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (exteriorHomogeneousPotential n P) x := by
  let l : ℤ := -(2 * (n : ℤ) + 1)
  have h : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (l : ℝ)) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have h' : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ l) x := by
    simpa only [Real.rpow_intCast] using h
  exact h'.mul hP.contDiffAt

private theorem continuous_unitGradient {F : Spatial → ℝ}
    (hSmooth : ∀ x ≠ 0, ContDiffAt ℝ 2 F x) :
    Continuous (fun z : UnitSpatialSphere => gradient F z.val) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hCont : ContinuousAt (fderiv ℝ F) z.val :=
    ((hSmooth z.val (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero))).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuousAt
  have hCont' : ContinuousAt (fun u : UnitSpatialSphere => fderiv ℝ F u.val) z :=
    hCont.comp continuous_subtype_val.continuousAt
  exact (toDual ℝ Spatial).symm.continuous.continuousAt.comp hCont'

set_option maxHeartbeats 2500000 in
private theorem polynomial_singular_of_exterior_gradient_zero (n : ℕ) {P : Spatial → ℝ}
    (hP : ContDiff ℝ 2 P)
    (hHom : ∀ (y : Spatial) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    {x : Spatial} (hUnit : ‖x‖ = 1)
    (hx : gradient (exteriorHomogeneousPotential n P) x = 0) :
    P x = 0 ∧ fderiv ℝ P x = 0 := by
  let F := exteriorHomogeneousPotential n P
  let l : ℤ := -(2 * (n : ℤ) + 1)
  let R (y : Spatial) := ‖y‖ ^ l
  have hNe : x ≠ 0 := norm_ne_zero_iff.mp (hUnit.trans_ne one_ne_zero)
  have hDerivative : fderiv ℝ F x = 0 := (toDual ℝ Spatial).symm.injective
    ((show (toDual ℝ Spatial).symm (fderiv ℝ F x) = 0 from hx).trans (map_zero _).symm)
  have hEuler := euler_fderiv_of_zpow_homogeneous
    ((spatialExterior_contDiffAt n hP hNe).differentiableAt (by norm_num))
    (fun _ ht => exteriorHomogeneousPotential_smul n hHom x ht)
  have hDegree : ((-((n : ℤ) + 1) : ℤ) : ℝ) ≠ 0 := by
    push_cast
    exact neg_ne_zero.mpr (by positivity : (n : ℝ) + 1 ≠ 0)
  change fderiv ℝ F x x = _ at hEuler
  rw [hDerivative, ContinuousLinearMap.zero_apply] at hEuler
  have hF₀ : F x = 0 := (mul_eq_zero.mp hEuler.symm).resolve_left hDegree
  have hR : R x = 1 := by simp only [R, hUnit, one_zpow]
  have hP₀ : P x = 0 := by
    change R x * P x = 0 at hF₀
    rwa [hR, one_mul] at hF₀
  have hRDiff : DifferentiableAt ℝ R x := by
    have h : ContDiffAt ℝ 1 (fun y : Spatial => ‖y‖ ^ (l : ℝ)) x :=
      (contDiffAt_norm ℝ hNe).rpow_const_of_ne (norm_ne_zero_iff.mpr hNe)
    exact (show ContDiffAt ℝ 1 R x by simpa only [R, Real.rpow_intCast] using h).differentiableAt le_rfl
  have hProduct : fderiv ℝ F x = R x • fderiv ℝ P x + P x • fderiv ℝ R x :=
    (hRDiff.hasFDerivAt.fun_mul ((hP.differentiable (by norm_num) x).hasFDerivAt)).fderiv
  rw [hDerivative, hP₀, hR, zero_smul, one_smul, add_zero] at hProduct
  exact ⟨hP₀, hProduct.symm⟩

set_option maxHeartbeats 1100000 in
/-- A vanishing exterior gradient is possible only in an interior singular
direction. The negative Euler degree forces the potential itself to vanish. -/
theorem isPathConnected_dipoleFrames_exteriorHomogeneousPotential
    (axis₀ ν : UnitSpatialSphere) (n : ℕ) (P : Spatial → ℝ) (hP : ContDiff ℝ 2 P)
    (hHom : ∀ (y : Spatial) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    (hSingular : {z : UnitSpatialSphere | P z.val = 0 ∧ fderiv ℝ P z.val = 0}.Countable) :
    let F := exteriorHomogeneousPotential n P
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      ⟪toIsometry p.1 (gradient F (axis axis₀ p.1⁻¹).val), (axis ν p.2).val⟫_ℝ < 0} := by
  let F := exteriorHomogeneousPotential n P
  let g (z : UnitSpatialSphere) := gradient F z.val
  have hZeros : {z | g z = 0}.Countable := by
    apply hSingular.mono
    intro z hz
    have hUnit : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    exact polynomial_singular_of_exterior_gradient_zero n hP hHom hUnit
      (show gradient F z.val = 0 from hz)
  have hGrad : Continuous g :=
    continuous_unitGradient (F := F) fun _ hx => spatialExterior_contDiffAt n hP hx
  change IsPathConnected {p : SpatialSO3 × SpatialSO3 |
    ⟪toIsometry p.1 (g (axis axis₀ p.1⁻¹)), (axis ν p.2).val⟫_ℝ < 0}
  exact isPathConnected_attractiveDipoleFrames axis₀ ν hGrad hZeros

/-- A nonzero harmonic quadrupole interacting with a dipole has a connected
strictly attractive region of labelled orientations. -/
theorem isPathConnected_dipoleFrames_exteriorQuadratic (axis₀ ν : UnitSpatialSphere)
    {a b c d e f : ℝ} (hTrace : a + b + c = 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    let F := exteriorHomogeneousPotential 2 (spatialQuadratic a b c d e f)
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      ⟪toIsometry p.1 (gradient F (axis axis₀ p.1⁻¹).val), (axis ν p.2).val⟫_ℝ < 0} := by
  let P := spatialQuadratic a b c d e f
  have hSingular : {z : UnitSpatialSphere | P z.val = 0 ∧ fderiv ℝ P z.val = 0}.Countable := by
    apply ((finite_spherical_singularZeros_spatialQuadratic hTrace hNonzero).preimage
      Subtype.val_injective.injOn).countable.mono
    intro z hz
    exact ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using z.property, hz.1,
      fun y _ => by rw [show fderiv ℝ P z.val = 0 from hz.2, ContinuousLinearMap.zero_apply]⟩
  exact isPathConnected_dipoleFrames_exteriorHomogeneousPotential axis₀ ν 2 P
    (contDiff_spatialQuadratic a b c d e f) (fun y t _ => spatialQuadratic_smul a b c d e f y t) hSingular

end Isomerization.SpatialSO3
