import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.IndependentMixedChargeRotation
import Isomerization.ProductQuadrupoleConnectivity

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

section Product

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "density₁" => (fun p : Positions S.card => ∑ l, α l * fragmentCoefficientDensity u (z l) p)
local notation "density₂" => (fun p : Positions (n - S.card) => ∑ l, β l * fragmentCoefficientDensity v (w l) p)
local notation "D₁" => (∫ p, density₁ p • bodyFrameChargeDipole m ν false Z₁ p)
local notation "D₂" => (∫ p, density₂ p • bodyFrameChargeDipole m ν true Z₂ p)
local notation "Q₁" => (∫ p, density₁ p • bodyFrameChargeQuadrupole m ν false Z₁ p)
local notation "Q₂" => (∫ p, density₂ p • bodyFrameChargeQuadrupole m ν true Z₂ p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
/-- The actual fourth-degree coefficient of two mixtures with vanishing
mean dipoles pairs their rotated mean quadrupoles. -/
theorem mixedProductBodyFrameCoefficient_four_eq_quadrupolePair
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hD₁ : D₁ = 0) (hD₂ : D₂ = 0) (U : SpatialSO3 × SpatialSO3) :
    mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 4 axis₀ U =
      coulombQuadrupoleBilinear axis₀.val (rotateQuadrupole U.1 Q₁) (rotateQuadrupole U.2 Q₂) := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let A := U.1.toIsometry
  let B := U.2.toIsometry
  let ZA := rotateConfiguration m₁ A Z₁
  let ZB := rotateConfiguration m₂ B Z₂
  let uA (i : i) := rotateClosedForm S.card A (u i)
  let vB (j : j) := rotateClosedForm (n - S.card) B (v j)
  let f (p : Positions S.card) := ∑ l, α l * fragmentCoefficientDensity uA (z l) p
  let g (p : Positions (n - S.card)) := ∑ l, β l * fragmentCoefficientDensity vB (w l) p
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have huA (l : i) : IsClosedFragmentGroundMinimizer m₁ ZA _ (uA l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ A _ (hu l)
  have hvB (l : j) : IsClosedFragmentGroundMinimizer m₂ ZB _ (vB l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ B _ (hv l)
  have hLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Positions S.card → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
      Integrable (fun p => f p • K p) := by
    obtain ⟨hCont, C, hC, hGrowth⟩ := hK
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ ZA h₁ hN₁.le uA huA z α K hCont hC d hGrowth
  have hRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Positions (n - S.card) → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
      Integrable (fun p => g p • K p) := by
    obtain ⟨hCont, C, hC, hGrowth⟩ := hK
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ ZB h₂ hN₂.le vB hvB w β K hCont hC d hGrowth
  have hLeftC := hLeft _ 3 (continuous_and_polynomialGrowth_bodyFrameQuarticFactor m ν false ZA S.card 1 axis₀.val he)
  have hRightC := hRight _ 3 (continuous_and_polynomialGrowth_bodyFrameQuarticFactor
    m ν true ZB (n - S.card) 1 axis₀.val he)
  have hCov₁ := bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α U.1
  have hCov₂ := bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β U.2
  have hD₁A : (∫ p, f p • bodyFrameChargeDipole m ν false ZA p) = 0 :=
    hCov₁.1.trans (by rw [hD₁, map_zero])
  have hD₂B : (∫ p, g p • bodyFrameChargeDipole m ν true ZB p) = 0 :=
    hCov₂.1.trans (by rw [hD₂, map_zero])
  have hCancel := bodyFrameMultipoleMatrixCoefficient_mixedProduct_cancel_lower
    m ν ZA ZB S uA vB z w α β axis₀.val he hN₁ hN₂
    (fun ab k s => integrable_bodyFrameMultipole_product_of_ground m ν ZA ZB S uA vB
      h₁ h₂ hN₁.le hN₂.le huA hvB (z ab.1) (w ab.2) axis₀.val k s)
    (hLeft _ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν false ZA S.card))
    (hRight _ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν true ZB (n - S.card)))
    (hLeft _ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false ZA S.card))
    (hRight _ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true ZB (n - S.card)))
    (by simpa only [toIsometry_one, LinearIsometryEquiv.coe_one, id_eq] using hLeftC)
    (by simpa only [toIsometry_one, LinearIsometryEquiv.coe_one, id_eq] using hRightC) hD₁A hD₂B
  exact hCancel.2.2.trans (congrArg₂ (coulombQuadrupoleBilinear axis₀.val · ·) hCov₁.2 hCov₂.2)

set_option maxHeartbeats 3800000 in
/-- Separate second-rank axial witnesses and zero mixed dipoles
give the strict-negative topology of the actual (2,2) reference. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuartic_quadrupoleQuadrupole_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hLow₁ : ∀ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 2 ≠ 0) :
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 4 axis₀
    Continuous P ∧ IsPathConnected {U | P U < 0} := by
  intro P
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).2 hLow₁
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).2 hLow₂
  have hQ₁ := bodyFrameMixedMeanQuadrupole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hLead₁
  have hQ₂ := bodyFrameMixedMeanQuadrupole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hLead₂
  have h₁t := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u hu z α
  have h₂t := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v hv w β
  have hEq : P = jointQuadrupoleAngular (coulombQuadrupoleBilinear axis₀.val)
      (fun _ : Unit => Q₁) (fun _ : Unit => Q₂) := by
    funext U
    simpa only [jointQuadrupoleAngular, Fintype.sum_unique] using
      mixedProductBodyFrameCoefficient_four_eq_quadrupolePair m ν Z₁ Z₂ S u v z w α β axis₀
        h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ U
  rw [hEq]
  have hEigen := jointQuadrupoleAngular_flowEigenfunction (coulombQuadrupoleBilinear axis₀.val)
    (fun _ : Unit => Q₁) (fun _ : Unit => Q₂)
    (fun _ => h₁t.1) (fun _ => h₁t.2) (fun _ => h₂t.1) (fun _ => h₂t.2)
  have hPath := isPathConnected_productQuadrupole_negative axis₀ Q₁ Q₂ h₁t.1 h₁t.2 hQ₁ h₂t.1 h₂t.2 hQ₂
  exact ⟨hEigen.continuous_f, hPath⟩

end Product

end Isomerization
