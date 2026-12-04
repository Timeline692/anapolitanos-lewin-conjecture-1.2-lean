import Isomerization.GroundDispersionStrictAngularSupersolution
import Isomerization.AngularFlowEigenfunctions

open Metric
open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxHeartbeats 2000000 in
/-- The exact rotated permanent coefficient of any retained multipole order
has the corresponding spherical harmonic eigenvalue along direction orbits. -/
def bodyFrameMultipoleMatrixCoefficient_axis_flowEigenfunction
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z w : ι → ℂ)
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (j : Fin 6) (e₀ : UnitSpatialSphere) :
    AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight
      ((j.val : ℝ) * ((j.val : ℝ) + 1) / 3) (fun U =>
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) A Z₁)
          (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
          (fun i => rotateClosedForm S.card A (u i))
          (fun i => rotateClosedForm (n - S.card) B (v i))
          z w (axis e₀ U).val j).re) := Classical.choice (by
  let f := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v z w j
  have hf : ContDiff ℝ 2 f := contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v z w j
  have hHom (x : Spatial) (t : ℝ) (_ : 0 < t) : f (t • x) = t ^ j.val * f x :=
    bodyFrameGroundCoulombDirection_smul m ν Z₁ Z₂ S A B u v z w j x t
  have hTrace (x : Spatial) : (spatialHessianMatrix f x).trace = 0 :=
    trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v z w hn₁ hn₂ h₁ h₂ hu hv j x
  have hEq (U : SpatialSO3) := bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S A B u v z w
    hn₁ hn₂ h₁ h₂ hu hv j (axis e₀ U).val (mem_sphere_zero_iff_norm.mp (axis e₀ U).property)
  simp_rw [← hEq]
  obtain ⟨du, Lu, hdu, hLu, hFirst, hSecond, hLap⟩ := exists_unitDirection_orbitJet f hf e₀
  refine ⟨⟨du, Lu, hf.continuous.comp (continuous_subtype_val.comp (continuous_axis e₀)),
    hdu, hLu, hFirst, hSecond, ?_⟩⟩
  intro U
  let e := axis e₀ U
  have he : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have he₀ : e.val ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hEigen := quadrupoleAverage_eigenvalue_of_homogeneous_harmonic f hf hHom hTrace e.val he₀
  have hSum := hLap U
  change 3 * (∑ k, quadrupoleAverageWeight k *
    deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) e.val))) 0) =
    3 * ∑ k, quadrupoleAverageWeight k * Lu k U at hSum
  rw [hEigen] at hSum
  change (∑ k, quadrupoleAverageWeight k * Lu k U) =
    -((j.val : ℝ) * ((j.val : ℝ) + 1) / 3) * f e.val
  linarith only [hSum])

end Isomerization
