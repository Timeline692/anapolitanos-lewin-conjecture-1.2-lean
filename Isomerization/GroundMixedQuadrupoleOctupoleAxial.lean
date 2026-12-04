import Isomerization.GroundMixedQuadrupoleOctupoleGeometry
import Isomerization.GroundMixedQuinticRightSource
import Isomerization.GroundMixedAxialMeanMoments

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The separation axis seen from the second fragment toward the first. -/
def quadrupoleOctupoleReversedAxis (e : UnitSpatialSphere) : UnitSpatialSphere :=
  ⟨-e.val, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using e.property⟩

@[simp] theorem axis_quadrupoleOctupoleReversedAxis (e : UnitSpatialSphere) (U : SpatialSO3) :
    (axis (quadrupoleOctupoleReversedAxis e) U).val = -(axis e U).val :=
  (toIsometry U).map_neg e.val

section Ground

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hN₁ : S.card = (nuclearFragment m ν false).electrons)
  (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))

local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "C₂" => mixedSpatialSymmetricCubic volume f₂ (fun x : Positions (n - S.card) =>
  chargeOctupoleTensor (fragmentPointCharge m ν true) (bodyFrameChargePosition m ν true Z₂ x))
local notation "Q₁" => (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x)
local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 10000000 in
/-- Exact Hessian trace formula in the frame of the second fragment,
using its octupole and the first fragment's relatively rotated quadrupole. -/
theorem mixedProductGroundQuintic_eq_quadrupoleOctupole_source
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hD₂ : (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hQ₂ : (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x) = 0)
    (U V : SpatialSO3) :
    Quintic (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 (C₂).polynomial)
        (axis (quadrupoleOctupoleReversedAxis axis₀) V⁻¹).val) *
          rotateQuadrupole (V⁻¹ * U) Q₁) := by
  let W := V⁻¹ * U
  let E := axis (quadrupoleOctupoleReversedAxis axis₀) V⁻¹
  let Z := rotateConfiguration (nuclearFragment m ν false) (toIsometry W) Z₁
  let ur (i : i) := rotateClosedForm S.card (toIsometry W) (u i)
  let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) x
  let q : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let r : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let x := bodyFrameChargePosition m ν false Z (k := S.card)
  let y := bodyFrameChargePosition m ν true Z₂ (k := n - S.card)
  have hq : ∑ i, q i = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ j, r j = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  have he : ‖E.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using E.property
  have hUr (i : i) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z _ (ur i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ (toIsometry W) (u i) (hu i)
  have hD₁i : Integrable (fun p => f p • bodyFrameChargeDipole m ν false Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z h₁ hN₁.le ur hUr z α _ hCont hB 1 hGrowth
  have hD₂i : Integrable (fun p => f₂ p • bodyFrameChargeDipole m ν true Z₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₂ h₂ hN₂.le v hv w β _ hCont hB 1 hGrowth
  have hQ₁i : Integrable (fun p => f p • bodyFrameChargeQuadrupole m ν false Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z h₁ hN₁.le ur hUr z α _ hCont hB 2 hGrowth
  have hQ₂i : Integrable (fun p => f₂ p • bodyFrameChargeQuadrupole m ν true Z₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₂ h₂ hN₂.le v hv w β _ hCont hB 2 hGrowth
  have hC₁i := integrable_mixedQuinticDipoleMoment_of_ground m ν false Z h₁ hN₁.le ur hUr z α E.val
  have hC₂i := integrable_mixedQuinticDipoleMoment_of_ground m ν true Z₂ h₂ hN₂.le v hv w β E.val
  have hO₁i := integrable_mixedOctupoleSourceTensor_of_ground m ν false Z h₁ hN₁.le ur hUr z α E.val
  have hO₂ := integral_chargeOctupoleSourceTensor_eq_halfHessian volume r y f₂ E.val he
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
  have hCov := bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α W
  have hD₁z : (∫ p, f p • bodyFrameChargeDipole m ν false Z p) = 0 :=
    hCov.1.trans (by rw [hD₁, map_zero])
  calc
    _ = ∫ p : Positions (n - S.card) × Positions S.card,
        chargeCrossSum r q (fun j i => coulombMultipoleCoeff E.val (x p.2 i - y p.1 j) 5) *
          (f₂ p.1 * f p.2) ∂(volume.prod volume) := by
      simpa only [E, axis_quadrupoleOctupoleReversedAxis] using
        mixedProductBodyFrameQuintic_eq_right_source_integral m ν Z₁ Z₂ S u v z w α β axis₀
          h₁ h₂ hN₁.le hN₂.le hu hv U V
    _ = _ := (chargeCrossSum_integral_independent_mixed_quintic r q y x f₂ f E.val he hr hq
      hD₂i hD₁i hC₂i hC₁i hQ₂i hQ₁i hO₂.1 hO₁i hD₂ hD₁z hQ₂).trans
      (congrArg Matrix.trace (congrArg₂ (· * ·) hO₂.2 hCov.2))

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 8000000 in
/-- Unrotated leading axial ranks two and three give continuity and a
path-connected negative region for the actual physical quintic. -/
theorem mixedProductGroundQuintic_quadrupoleOctupole_of_axial
    (hLowL : ∀ e ∈ complexNullCone, ∀ d < (2 : ℕ),
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLowR : ∀ e ∈ complexNullCone, ∀ d < (3 : ℕ),
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 ≠ 0)
    (hR : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e 3 ≠ 0) :
    Continuous Quintic ∧ IsPathConnected {p | Quintic p < 0} := by
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).mpr
    (fun e he => hLowL e he 1 (by decide))
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).mpr
    (fun e he => hLowR e he 1 (by decide))
  have hQ₂ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv
    (fun e he => hLowR e he 2 (by decide))
  have hQ₁n := bodyFrameMixedMeanQuadrupole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hL
  have hC₂n := bodyFrameMixedMeanOctupole_nonzero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hR
  have hQ₁t := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u hu z α
  have hC₂t : (C₂).Tracefree :=
    tracefree_mixedSpatialSymmetricCubic volume f₂ _
      (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
      (fun x => chargeOctupoleTensor_tracefree (fragmentPointCharge m ν true)
        (bodyFrameChargePosition m ν true Z₂ x))
  exact continuous_and_isPathConnected_of_quadrupoleOctupole_source_coefficient
    (quadrupoleOctupoleReversedAxis axis₀) C₂ hC₂t hC₂n Q₁ hQ₁t.1 hQ₁t.2 hQ₁n Quintic
    (mixedProductGroundQuintic_eq_quadrupoleOctupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ hQ₂)

end Ground
end Isomerization
