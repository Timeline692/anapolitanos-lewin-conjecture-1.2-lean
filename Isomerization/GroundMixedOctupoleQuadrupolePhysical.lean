import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundMixedOctupoleQuadrupoleCubicMoments

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxHeartbeats 9000000 in
/-- Exact source-frame Hessian identity for the physical ground mixtures.
The isolated ground bounds supply all needed moment integrals. -/
theorem mixedProductGroundQuintic_eq_octupoleQuadrupole_source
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
    let C (x : Positions S.card) :=
      chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x)
    (∫ x, f x • bodyFrameChargeDipole m ν false Z₁ x) = 0 →
    (∫ x, g x • bodyFrameChargeDipole m ν true Z₂ x) = 0 →
    (∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0 →
    ∀ U V, mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀ (U, V) =
      Matrix.trace (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3
        (mixedSpatialSymmetricCubic volume f C).polynomial) (axis axis₀ U⁻¹).val) *
          rotateQuadrupole (U⁻¹ * V) (∫ x, g x • bodyFrameChargeQuadrupole m ν true Z₂ x)) := by
  intro f g C hD₁ hD₂ hQ₁
  have hC : ∀ i j k, Integrable (fun x => f x * (C x).slice i j k) :=
    integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν false Z₁ h₁ hN₁.le u hu z α
  refine mixedProductBodyFrameQuintic_eq_octupoleQuadrupole_source m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hC hD₁ hD₂ hQ₁ ?_
  intro E W
  let Z := rotateConfiguration (nuclearFragment m ν true) (toIsometry W) Z₂
  let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry W) (v j)
  have hvr (j : j) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z _ (vr j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₂ (toIsometry W) (v j) (hv j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ab s
    exact integrable_bodyFrameQuintic_product_of_ground m ν Z₁ Z S u vr
      h₁ h₂ hN₁.le hN₂.le hu hvr (z ab.1) (w ab.2) E.val s
  · exact integrable_mixedQuinticDipoleMoment_of_ground m ν false Z₁ h₁ hN₁.le u hu z α E.val
  · exact integrable_mixedQuinticDipoleMoment_of_ground m ν true Z h₂ hN₂.le vr hvr w β E.val
  · exact integrable_mixedOctupoleSourceTensor_of_ground m ν true Z h₂ hN₂.le vr hvr w β E.val

/-- A strict negative orientation set for the physical octupole–quadrupole
ground reference is path connected. -/
theorem isPathConnected_mixedProductGroundQuintic_octupoleQuadrupole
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
    let C (x : Positions S.card) :=
      chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x)
    (mixedSpatialSymmetricCubic volume f C).Nonzero →
    (∫ x, g x • bodyFrameChargeQuadrupole m ν true Z₂ x) ≠ 0 →
    (∫ x, f x • bodyFrameChargeDipole m ν false Z₁ x) = 0 →
    (∫ x, g x • bodyFrameChargeDipole m ν true Z₂ x) = 0 →
    (∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0 →
    IsPathConnected {p | mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀ p < 0} := by
  intro f g C hCn hQn hD₁ hD₂ hQ₁
  have hC : ∀ i j k, Integrable (fun x => f x * (C x).slice i j k) :=
    integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν false Z₁ h₁ hN₁.le u hu z α
  have hQ := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v hv w β
  exact isPathConnected_of_octupoleQuadrupole_source_coefficient axis₀
    (mixedSpatialSymmetricCubic volume f C)
    (tracefree_mixedSpatialSymmetricCubic volume f C hC
      (fun x => chargeOctupoleTensor_tracefree (fragmentPointCharge m ν false)
        (bodyFrameChargePosition m ν false Z₁ x)))
    hCn _ hQ.1 hQ.2 hQn _
    (mixedProductGroundQuintic_eq_octupoleQuadrupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ hQ₁)

end Isomerization
