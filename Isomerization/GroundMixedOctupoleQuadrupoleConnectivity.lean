import Isomerization.GroundMixedOctupoleQuadrupoleFactorization
import Isomerization.GroundMixedOctupoleQuadrupoleHessian
import Isomerization.GroundQuinticCoefficientCovariance

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

private theorem rotateClosedForm_one (n : ℕ) (u : sobolevGraphClosure n) :
    rotateClosedForm n 1 u = u := by
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq (rotateClosedForm n 1).continuous continuous_id) ?_
  intro ψ
  rw [rotateClosedForm_core]
  congr 1

private theorem rotateConfiguration_one (m : Molecule) (Z : Configuration m) :
    rotateConfiguration m 1 Z = Z := by
  apply Subtype.ext
  funext i
  rfl

section Ensemble

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

set_option quotPrecheck false

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "U₀" => (fun ij : i × j => u ij.1)
local notation "V₀" => (fun ij : i × j => v ij.2)
local notation "zw" => (fun ab : a × b => fun ij : i × j => z ab.1 ij.1 * w ab.2 ij.2)
local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "cubic₁" => (fun x : Positions S.card =>
  chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x))
local notation "C₁" => mixedSpatialSymmetricCubic volume f₁ cubic₁
local notation "Q₂" => (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x)

/-- Physical inverse-sixth coefficient for independently rotating fragment mixtures. -/
def mixedProductBodyFrameQuintic (axis₀ : UnitSpatialSphere) (p : SpatialSO3 × SpatialSO3) : ℝ :=
  ∑ ab : a × b, (α ab.1 * β ab.2) *
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration m₁ (toIsometry p.1) Z₁)
      (rotateConfiguration m₂ (toIsometry p.2) Z₂) S
      (fun ij : i × j => rotateClosedForm S.card (toIsometry p.1) (U₀ ij))
      (fun ij : i × j => rotateClosedForm (n - S.card) (toIsometry p.2) (V₀ ij))
      (zw ab) (zw ab) axis₀.val 5).re

theorem mixedProductBodyFrameQuintic_source (axis₀ : UnitSpatialSphere) (U V : SpatialSO3) :
    mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀ (U, V) =
      ∑ ab : a × b, (α ab.1 * β ab.2) * (bodyFrameMultipoleMatrixCoefficient m ν Z₁
        (rotateConfiguration m₂ (toIsometry (U⁻¹ * V)) Z₂) S U₀
        (fun ij : i × j => rotateClosedForm (n - S.card) (toIsometry (U⁻¹ * V)) (V₀ ij))
        (zw ab) (zw ab) (axis axis₀ U⁻¹).val 5).re := by
  have hRight : toIsometry U * toIsometry (U⁻¹ * V) = toIsometry V := by
    rw [← toIsometry_mul, mul_inv_cancel_left]
  have hAxis : toIsometry U (axis axis₀ U⁻¹).val = axis₀.val :=
    congrArg Subtype.val (by rw [← axis_mul, mul_inv_cancel, axis_one] :
      axis (axis axis₀ U⁻¹) U = axis₀)
  unfold mixedProductBodyFrameQuintic
  refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
  have h := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S 1
    (toIsometry (U⁻¹ * V)) (toIsometry U) U₀ V₀ (zw ab) (zw ab) (axis axis₀ U⁻¹).val 5
  simpa only [mul_one, hRight, hAxis, rotateClosedForm_one, rotateConfiguration_one] using
    congrArg Complex.re h

local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β

local notation "MomentIntegrability" => (∀ (E : UnitSpatialSphere) (W : SpatialSO3),
      let Z := rotateConfiguration m₂ (toIsometry W) Z₂
      let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry W) (v j)
      let V (ij : i × j) := vr ij.2
      let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) x
      let q := fragmentPointCharge m ν false (n := S.card)
      let r := fragmentPointCharge m ν true (n := n - S.card)
      let x := bodyFrameChargePosition m ν false Z₁ (k := S.card)
      let y := bodyFrameChargePosition m ν true Z (k := n - S.card)
      let K := bodyFrameCrossKernelSum m ν Z₁ Z (fun d => coulombMultipoleCoeff E.val d 5)
      (∀ (ab : a × b) (s : Spins n), Integrable (fun p => (K p : ℂ) *
        conj (bodyFrameProductSumValue S U₀ V (zw ab) s p) * bodyFrameProductSumValue S U₀ V (zw ab) s p)) ∧
      Integrable (fun p => f₁ p • (∑ l, q l • coulombQuinticDipoleMomentKernel E.val (x p l))) ∧
      Integrable (fun p => g p • (∑ l, r l • coulombQuinticDipoleMomentKernel E.val (y p l))) ∧
      Integrable (fun p => g p • (∑ l, r l • coulombOctupoleSourceTensor E.val (y p l))))

set_option maxHeartbeats 10000000 in
/-- The actual weighted quintic is the exterior source Hessian paired
with the relatively rotated target quadrupole. -/
theorem mixedProductBodyFrameQuintic_eq_octupoleQuadrupole_source
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC : ∀ i j k, Integrable (fun x => f₁ x * (cubic₁ x).slice i j k))
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hD₂ : (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0)
    (hK : MomentIntegrability) (U V : SpatialSO3) :
    Quintic axis₀ (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 (C₁).polynomial)
        (axis axis₀ U⁻¹).val) * rotateQuadrupole (U⁻¹ * V) Q₂) := by
  let E := axis axis₀ U⁻¹
  let W := U⁻¹ * V
  let Z := rotateConfiguration m₂ (toIsometry W) Z₂
  let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry W) (v j)
  let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) x
  have he : ‖E.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using E.property
  have hvr (j : j) : IsClosedFragmentGroundMinimizer m₂ Z _ (vr j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ (toIsometry W) (v j) (hv j)
  obtain ⟨hp, hc₁, hc₂, ho₂⟩ := hK E W
  have ho₁ := integral_chargeOctupoleSourceTensor_eq_halfHessian volume
    (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁)
    f₁ E.val he hC
  have hIntD₁ : Integrable (fun p => f₁ p • bodyFrameChargeDipole m ν false Z₁ p) := by
    obtain ⟨hCont, A, hA, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z₁ h₁ hN₁.le u hu z α _ hCont hA 1 hGrowth
  have hIntD₂ : Integrable (fun p => g p • bodyFrameChargeDipole m ν true Z p) := by
    obtain ⟨hCont, A, hA, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z h₂ hN₂.le vr hvr w β _ hCont hA 1 hGrowth
  have hIntQ₁ : Integrable (fun p => f₁ p • bodyFrameChargeQuadrupole m ν false Z₁ p) := by
    obtain ⟨hCont, A, hA, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z₁ h₁ hN₁.le u hu z α _ hCont hA 2 hGrowth
  have hIntQ₂ : Integrable (fun p => g p • bodyFrameChargeQuadrupole m ν true Z p) := by
    obtain ⟨hCont, A, hA, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z h₂ hN₂.le vr hvr w β _ hCont hA 2 hGrowth
  have hCov := bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β W
  have hzero : (∫ x, g x • bodyFrameChargeDipole m ν true Z x) = 0 :=
    hCov.1.trans (by rw [hD₂, map_zero])
  calc
    _ = _ := mixedProductBodyFrameQuintic_source m ν Z₁ Z₂ S u v z w α β axis₀ U V
    _ = _ := (bodyFrameMultipoleMatrixCoefficient_mixedProduct_octupoleQuadrupole m ν Z₁ Z S
      u vr z w α β E.val he hN₁ hN₂ hp hIntD₁ hIntD₂ hc₁ hc₂ hIntQ₁ hIntQ₂ ho₁.1 ho₂ hD₁ hzero hQ₁).trans
        (congrArg Matrix.trace (congrArg₂ (· * ·) ho₁.2 hCov.2))

/-- The negative physical coefficient set of an octupole–quadrupole
reference is path connected. The weighted kernel hypotheses are stated
in the physical body frames in which the product integrations are taken. -/
theorem isPathConnected_mixedProductBodyFrameQuintic_octupoleQuadrupole
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC : ∀ i j k, Integrable (fun x => f₁ x * (cubic₁ x).slice i j k))
    (hCn : (C₁).Nonzero) (hQ₂sym : Q₂ᵀ = Q₂) (hQ₂trace : (Q₂).trace = 0) (hQ₂nonzero : Q₂ ≠ 0)
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hD₂ : (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0)
    (hK : MomentIntegrability) :
    IsPathConnected {p | Quintic axis₀ p < 0} :=
  isPathConnected_of_octupoleQuadrupole_source_coefficient axis₀ C₁
    (tracefree_mixedSpatialSymmetricCubic volume f₁ cubic₁ hC
      (fun x => chargeOctupoleTensor_tracefree (fragmentPointCharge m ν false)
        (bodyFrameChargePosition m ν false Z₁ x)))
    hCn Q₂ hQ₂sym hQ₂trace hQ₂nonzero _
    (mixedProductBodyFrameQuintic_eq_octupoleQuadrupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hC hD₁ hD₂ hQ₁ hK)

end Ensemble
end Isomerization
