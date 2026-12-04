import Isomerization.GroundMixedOctupoleQuadrupolePhysical

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The cubic exterior Hessian pairing is continuous in both physical
orientation variables. -/
theorem continuous_of_octupoleQuadrupole_source_coefficient
    (axis₀ : UnitSpatialSphere) (C : SpatialSymmetricCubic)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (P : SpatialSO3 × SpatialSO3 → ℝ)
    (hP : ∀ U V, P (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial)
        (axis axis₀ U⁻¹).val) * rotateQuadrupole (U⁻¹ * V) Q)) : Continuous P := by
  let F := exteriorHomogeneousPotential 3 C.polynomial
  have hSmooth : ContDiffOn ℝ 2 F {x | x ≠ 0} := by
    intro e he
    have hr : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ ((-7 : ℤ) : ℝ)) e :=
      (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
    have hr' : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ (-7 : ℤ)) e := by
      simpa only [Real.rpow_intCast] using hr
    exact (hr'.mul C.contDiff_polynomial.contDiffAt).contDiffWithinAt
  have hInv : Continuous (fun p : SpatialSO3 × SpatialSO3 => p.1⁻¹) :=
    continuous_inverse.comp continuous_fst
  have hAxis : Continuous (fun p : SpatialSO3 × SpatialSO3 => axis axis₀ p.1⁻¹) :=
    (continuous_axis axis₀).comp hInv
  have hH := (continuous_spatialHessianMatrix_unitSphere hSmooth).comp hAxis
  have hR : Continuous (fun p : SpatialSO3 × SpatialSO3 => ((p.1⁻¹ * p.2 : SpatialSO3)).val) :=
    continuous_subtype_val.comp (hInv.mul continuous_snd)
  have hQ : Continuous (fun p : SpatialSO3 × SpatialSO3 => rotateQuadrupole (p.1⁻¹ * p.2) Q) :=
    (hR.mul continuous_const).mul hR.matrix_transpose
  have hM := ((continuous_const : Continuous (fun _ : SpatialSO3 × SpatialSO3 => (1 / 2 : ℝ))).smul hH).mul hQ
  have hEq : P = fun p => Matrix.trace (((1 / 2 : ℝ) •
      spatialHessianMatrix F (axis axis₀ p.1⁻¹).val) * rotateQuadrupole (p.1⁻¹ * p.2) Q) :=
    funext fun p => hP p.1 p.2
  rw [hEq]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hM)

/-- Continuity in both rigid frames of the exact physical quintic for a
source with zero dipole and quadrupole and a target with zero dipole. -/
theorem continuous_mixedProductGroundQuintic_octupoleQuadrupole
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j)) :
    let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
    let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) x
    (∫ x, f x • bodyFrameChargeDipole m ν false Z₁ x) = 0 →
    (∫ x, g x • bodyFrameChargeDipole m ν true Z₂ x) = 0 →
    (∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0 →
    Continuous (mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀) := by
  intro f g hD₁ hD₂ hQ₁
  exact continuous_of_octupoleQuadrupole_source_coefficient axis₀ _ _ _
    (mixedProductGroundQuintic_eq_octupoleQuadrupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ hQ₁)

end Isomerization
