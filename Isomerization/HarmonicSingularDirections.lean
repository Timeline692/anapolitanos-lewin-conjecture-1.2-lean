import Isomerization.HomogeneousJetCoefficients
import Isomerization.HarmonicTangentDifferential
import Isomerization.SphericalCriticalIsolation
import Isomerization.DipoleExteriorFrames
import Isomerization.QuadrupoleExtremalFrames

open Set
open scoped Topology InnerProductSpace Matrix BigOperators

noncomputable section
namespace Isomerization

/-- Any singular unit direction of a nonzero harmonic diagonal tensor
is isolated among the zeros of the first differential on the sphere. -/
theorem harmonic_tensor_isolated_spherical_singular_direction {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (z : UnitSpatialSphere) (hz₀ : A (fun _ => z.val) = 0)
    (hz₁ : fderiv ℝ (fun x : Spatial => A (fun _ => x)) z.val = 0) :
    ∃ r > 0, ∀ y : Spatial, ‖y‖ = 1 → y ≠ z.val → ‖y - z.val‖ < r →
      fderiv ℝ (fun x : Spatial => A (fun _ => x)) y ≠ 0 := by
  obtain ⟨k, H, K, hk, hK, hSmooth, hH, hHom, hEuler, hTrace, hAxis, hRem⟩ :=
    translated_harmonic_tensor_first_jet A z.val hNonzero hHarm hz₀ hz₁
  obtain ⟨c, hc, hTangent⟩ := harmonic_first_differential_lower_bound_on_tangent z
    (by omega : 0 < k) hSmooth hH hHom hEuler hTrace hAxis
  have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hSucc : k-1+1 = k := by omega
  exact sphere_first_differential_ne_zero_near_of_leading_jet hz (k-1) hc hK
    (hSmooth.differentiable (by norm_num)) (fun u t _ => by rw [hSucc]; exact hHom u t)
    hAxis hTangent (fun u hu => by rw [hSucc]; exact hRem u hu)

/-- A nonzero harmonic homogeneous polynomial, written as a diagonal tensor,
has only finitely many singular directions on the sphere. -/
theorem finite_harmonic_tensor_spherical_singular_directions {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0) :
    {z : UnitSpatialSphere | A (fun _ => z.val) = 0 ∧
      fderiv ℝ (fun x : Spatial => A (fun _ => x)) z.val = 0}.Finite := by
  let P (x : Spatial) := A (fun _ => x)
  let S : Set Spatial := Metric.sphere 0 1 ∩ {x | P x = 0 ∧ fderiv ℝ P x = 0}
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous
  have hClosed : IsClosed {x | P x = 0 ∧ fderiv ℝ P x = 0} :=
    (isClosed_eq hP.continuous continuous_const).inter (isClosed_eq hDP continuous_const)
  have hCompact : IsCompact S := (isCompact_sphere (0 : Spatial) 1).inter_right hClosed
  have hFinite : S.Finite := by
    apply hCompact.finite
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    let z' : UnitSpatialSphere := ⟨z.val, z.property.1⟩
    obtain ⟨r, hr, hIsol⟩ := harmonic_tensor_isolated_spherical_singular_direction A
      hNonzero hHarm z' z.property.2.1 z.property.2.2
    apply isOpen_induced_iff.mpr
    refine ⟨Metric.ball z.val r, Metric.isOpen_ball, ?_⟩
    ext y
    change (‖y.val - z.val‖ < r) ↔ y = z
    constructor
    · intro hy
      by_contra hyz
      have hNe : y.val ≠ z.val := fun h => hyz (Subtype.ext h)
      have hNorm : ‖y.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using y.property.1
      exact (hIsol y.val hNorm hNe hy) y.property.2.2
    · rintro rfl
      simpa only [sub_self, norm_zero] using hr
  exact (hFinite.preimage Subtype.val_injective.injOn).subset (by
    intro z hz
    exact ⟨z.property, hz⟩)

/-- A vanishing exterior Hessian lies in the finite set of interior singular
directions of the underlying harmonic homogeneous polynomial. -/
theorem finite_harmonic_tensor_exteriorHessianZeros {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0) :
    {z : UnitSpatialSphere | fderiv ℝ
      (fderiv ℝ (exteriorHomogeneousPotential n (fun x : Spatial => A (fun _ => x)))) z.val = 0}.Finite := by
  let P (x : Spatial) := A (fun _ => x)
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  have hHom (x : Spatial) (t : ℝ) (_ : 0 < t) : P (t • x) = t^n * P x :=
    diagonal_tensor_smul A x t
  apply (finite_harmonic_tensor_spherical_singular_directions A hNonzero hHarm).subset
  intro z hz
  have hzUnit : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hNe : z.val ≠ 0 := norm_ne_zero_iff.mp (hzUnit.trans_ne one_ne_zero)
  obtain ⟨h₀, h₁, _⟩ := polynomial_zero_jet_of_exteriorHessian_zero n hNe hHom
    (fun _ _ => hP.contDiffAt) hz
  exact ⟨h₀, h₁⟩

namespace SpatialSO3

/-- An arbitrary-degree nonzero harmonic source has path-connected strictly
attractive proper rotation pairs against a dipole. -/
theorem isPathConnected_dipoleFrames_exteriorHarmonicTensor {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (axis₀ ν : UnitSpatialSphere) :
    let F := exteriorHomogeneousPotential n (fun x : Spatial => A (fun _ => x))
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      ⟪toIsometry p.1 (gradient F (axis axis₀ p.1⁻¹).val), (axis ν p.2).val⟫_ℝ < 0} := by
  let P (x : Spatial) := A (fun _ => x)
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  exact isPathConnected_dipoleFrames_exteriorHomogeneousPotential axis₀ ν n P hP
    (fun u t _ => diagonal_tensor_smul A u t)
    (finite_harmonic_tensor_spherical_singular_directions A hNonzero hHarm).countable

/-- The finite Hessian-zero result provides the arbitrary-degree quadrupole
connectivity criterion as soon as two signed interior directions are given. -/
theorem isPathConnected_quadrupoleFrames_exteriorHarmonicTensor_of_signs {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (axis₀ : UnitSpatialSphere) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (yn yp : UnitSpatialSphere) (hyn : A (fun _ => yn.val) < 0) (hyp : 0 < A (fun _ => yp.val)) :
    let F := exteriorHomogeneousPotential n (fun x : Spatial => A (fun _ => x))
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1) Q p.2 < 0} := by
  let P (x : Spatial) := A (fun _ => x)
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  exact isPathConnected_quadrupole_exteriorHomogeneousPotential axis₀ n P Q hP
    (fun u t _ => diagonal_tensor_smul A u t) (fun z => hHarm z.val)
    (finite_harmonic_tensor_exteriorHessianZeros A hNonzero hHarm).countable
    hQ hQt hQn yn yp hyn hyp

end SpatialSO3
end Isomerization
