import Isomerization.ProductDipoleReferenceConnectivity
import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.GroundMixedCoefficientProductIntegral

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

/-- The ordered dipole–quadrupole difference survives independent averaging.
Neutrality is pointwise, while any dipole cancellation can occur in the mean. -/
theorem chargeCrossSum_integral_independent_mixed_cubic
    {X Y i j : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype i] [Fintype j]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (q : i → ℝ) (r : j → ℝ) (x : X → i → Spatial) (y : Y → j → Spatial)
    (f : X → ℝ) (g : Y → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hq : ∑ a, q a = 0) (hr : ∑ b, r b = 0) :
    let D₁ (u : X) := chargeDipole q (x u)
    let D₂ (v : Y) := chargeDipole r (y v)
    let Q₁ (u : X) := chargeQuadrupoleTensor q (x u)
    let Q₂ (v : Y) := chargeQuadrupoleTensor r (y v)
    Integrable (fun u => f u • D₁ u) μ → Integrable (fun v => g v • D₂ v) ν →
    Integrable (fun u => f u • Q₁ u) μ → Integrable (fun v => g v • Q₂ v) ν →
    (∫ p : X × Y, chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) 3) * (f p.1 * g p.2) ∂μ.prod ν) =
      coulombDipoleQuadrupoleBilinear e (∫ u, f u • D₁ u ∂μ) (∫ v, g v • Q₂ v ∂ν) -
      coulombDipoleQuadrupoleBilinear e (∫ v, g v • D₂ v ∂ν) (∫ u, f u • Q₁ u ∂μ) := by
  intro D₁ D₂ Q₁ Q₂ hD₁ hD₂ hQ₁ hQ₂
  let L := coulombDipoleQuadrupoleBilinear e
  have hDQ := integral_mixedQuintic_bilinear L D₁ Q₂ f g hD₁ hQ₂
  have hQD := integral_mixedQuintic_bilinear L.flip Q₁ D₂ f g hQ₁ hD₂
  have h₃ (p : X × Y) : chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) 3) =
      L (D₁ p.1) (Q₂ p.2) - L.flip (Q₁ p.1) (D₂ p.2) :=
    chargeCrossSum_cubic_of_neutral q r (x p.1) (y p.2) e he hq hr
  simp only [h₃, sub_mul]
  exact (integral_sub hDQ.1 hQD.1).trans (congrArg₂ (· - ·) hDQ.2 hQD.2)

/-- The quadrupole–dipole pairing has a continuous coefficient and a
path-connected strict negative region for every nonzero physical dipole. -/
theorem continuous_and_isPathConnected_productQuadrupoleDipole_cubic
    (e : UnitSpatialSphere) (Q : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hQ : Q ≠ 0)
    (d : Spatial) (hd : d ≠ 0) :
    let P (p : Frames) := -coulombDipoleQuadrupoleBilinear e.val
      (toIsometry p.2 d) (rotateQuadrupole p.1 Q)
    Continuous P ∧ IsPathConnected {p | P p < 0} := by
  intro P
  let r : ℝ := ‖d‖
  have hr : 0 < r := norm_pos_iff.mpr hd
  let ν : UnitSpatialSphere := ⟨r⁻¹ • d, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'⟩
  have hD : r • ν.val = d := smul_inv_smul₀ hr.ne' _
  let F (p : Frames) := -coulombDipoleQuadrupoleBilinear e.val
    (toIsometry p.2 ν.val) (rotateQuadrupole p.1 Q)
  have hEq (p : Frames) : P p = r * F p := by
    change -coulombDipoleQuadrupoleBilinear e.val (toIsometry p.2 d) (rotateQuadrupole p.1 Q) = r * F p
    rw [← hD, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact (mul_neg _ _).symm
  have hU : Continuous (fun p : Frames => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hR : Continuous (fun p : Frames => rotateQuadrupole p.1 Q) :=
    (hU.mul continuous_const).mul hU.matrix_transpose
  have hDcont : Continuous (fun p : Frames => toIsometry p.2 ν.val) :=
    (continuous_subtype_val.comp (continuous_axis ν)).comp continuous_snd
  have hF : Continuous F :=
    ((coulombDipoleQuadrupoleBilinear e.val).continuous₂.comp (hDcont.prodMk hR)).neg
  refine ⟨(continuous_const.mul hF).congr (fun p => (hEq p).symm), ?_⟩
  have hGeom := isPathConnected_productQuadrupoleDipole_negative e ν Q hQS hQT hQ
  convert hGeom using 1
  ext p
  change P p < 0 ↔ F p < 0
  rw [hEq, mul_neg_iff]
  exact ⟨fun h => h.elim (fun a => a.2) (fun a => (hr.not_gt a.1).elim), fun h => Or.inl ⟨hr, h⟩⟩

/-- Reversing the order of the two frame variables and the sign of the
dipole gives the dipole–quadrupole region with the physical positive pairing. -/
theorem continuous_and_isPathConnected_productDipoleQuadrupole_cubic
    (e : UnitSpatialSphere) (Q : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hQ : Q ≠ 0)
    (d : Spatial) (hd : d ≠ 0) :
    let P (p : Frames) := coulombDipoleQuadrupoleBilinear e.val
      (toIsometry p.1 d) (rotateQuadrupole p.2 Q)
    Continuous P ∧ IsPathConnected {p | P p < 0} := by
  intro P
  let A (p : Frames) := -coulombDipoleQuadrupoleBilinear e.val
    (toIsometry p.2 (-d)) (rotateQuadrupole p.1 Q)
  have hGeom : Continuous A ∧ IsPathConnected {p | A p < 0} :=
    continuous_and_isPathConnected_productQuadrupoleDipole_cubic e Q hQS hQT hQ (-d) (neg_ne_zero.mpr hd)
  have hSwap (p : Frames) : A p.swap = P p := by
    simp only [A, P, Prod.swap, map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  refine ⟨(hGeom.1.comp continuous_swap).congr hSwap, ?_⟩
  have hPre : IsPathConnected ((Homeomorph.prodComm SpatialSO3 SpatialSO3) ⁻¹' {p | A p < 0}) :=
    (Homeomorph.prodComm SpatialSO3 SpatialSO3).isPathConnected_preimage.mpr hGeom.2
  convert hPre using 1
  ext p
  change P p < 0 ↔ A p.swap < 0
  rw [hSwap]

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
local notation "D₁" => (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x)
local notation "D₂" => (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x)
local notation "Q₁" => (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x)
local notation "Q₂" => (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x)
local notation "Cubic" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 3 axis₀

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 9000000 in
/-- The actual mixed cubic coefficient in arbitrary laboratory orientations
is the ordered difference of the rotated physical mean dipole–quadrupole pairings. -/
theorem mixedProductGroundCubic_eq_dipoleQuadrupole_difference (U V : SpatialSO3) :
    Cubic (U, V) =
      coulombDipoleQuadrupoleBilinear axis₀.val (toIsometry U D₁) (rotateQuadrupole V Q₂) -
      coulombDipoleQuadrupoleBilinear axis₀.val (toIsometry V D₂) (rotateQuadrupole U Q₁) := by
  let Y₁ := rotateConfiguration (nuclearFragment m ν false) (toIsometry U) Z₁
  let Y₂ := rotateConfiguration (nuclearFragment m ν true) (toIsometry V) Z₂
  let ur (i : i) := rotateClosedForm S.card (toIsometry U) (u i)
  let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry V) (v j)
  let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) x
  let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) x
  let q : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let r : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let x := bodyFrameChargePosition m ν false Y₁ (k := S.card)
  let y := bodyFrameChargePosition m ν true Y₂ (k := n - S.card)
  have hq : ∑ i, q i = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ j, r j = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have hUr (i : i) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Y₁ _ (ur i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ (toIsometry U) (u i) (hu i)
  have hVr (j : j) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Y₂ _ (vr j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₂ (toIsometry V) (v j) (hv j)
  have hD₁i : Integrable (fun p => f p • bodyFrameChargeDipole m ν false Y₁ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Y₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₁ h₁ hN₁.le ur hUr z α _ hCont hB 1 hGrowth
  have hD₂i : Integrable (fun p => g p • bodyFrameChargeDipole m ν true Y₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameDipole m ν true Y₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₂ h₂ hN₂.le vr hVr w β _ hCont hB 1 hGrowth
  have hQ₁i : Integrable (fun p => f p • bodyFrameChargeQuadrupole m ν false Y₁ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Y₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₁ h₁ hN₁.le ur hUr z α _ hCont hB 2 hGrowth
  have hQ₂i : Integrable (fun p => g p • bodyFrameChargeQuadrupole m ν true Y₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Y₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Y₂ h₂ hN₂.le vr hVr w β _ hCont hB 2 hGrowth
  have hCov₁ := bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α U
  have hCov₂ := bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β V
  let L (d : Spatial) (Q : M) : ℝ := coulombDipoleQuadrupoleBilinear axis₀.val d Q
  calc
    _ = ∫ p : Positions S.card × Positions (n - S.card),
        chargeCrossSum q r (fun i j => coulombMultipoleCoeff axis₀.val (y p.2 j - x p.1 i) 3) *
          (f p.1 * g p.2) ∂(volume.prod volume) :=
      bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground m ν Y₁ Y₂ S ur vr z w α β
        3 axis₀.val h₁ h₂ hN₁.le hN₂.le hUr hVr
    _ = _ := (chargeCrossSum_integral_independent_mixed_cubic q r x y f g axis₀.val he hq hr
      hD₁i hD₂i hQ₁i hQ₂i).trans (congrArg₂ (· - ·)
        (congrArg₂ L hCov₁.1 hCov₂.2) (congrArg₂ L hCov₂.1 hCov₁.2))

include h₁ h₂ hN₁ hN₂ hu hv in
/-- Unrotated axial ranks two and one give continuity and a path-connected
strict negative set for the physical mixed cubic coefficient. -/
theorem mixedProductGroundCubic_quadrupoleDipole_of_axial
    (hLow : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0)
    (hL : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 ≠ 0)
    (hR : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 ≠ 0) :
    Continuous Cubic ∧ IsPathConnected {p | Cubic p < 0} := by
  have hD₀ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).mpr hLow
  have hD := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hR
  have hQ := bodyFrameMixedMeanQuadrupole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hL
  have hQt := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u hu z α
  have hEq : Cubic = fun p => -coulombDipoleQuadrupoleBilinear axis₀.val
      (toIsometry p.2 D₂) (rotateQuadrupole p.1 Q₁) := by
    funext ⟨U, V⟩
    rw [mixedProductGroundCubic_eq_dipoleQuadrupole_difference m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv, hD₀, map_zero, map_zero, ContinuousLinearMap.zero_apply, zero_sub]
  rw [hEq]
  exact continuous_and_isPathConnected_productQuadrupoleDipole_cubic axis₀ Q₁ hQt.1 hQt.2 hQ D₂ hD

include h₁ h₂ hN₁ hN₂ hu hv in
/-- The dipole–quadrupole order gives continuity and a path-connected
strict negative set for the same labelled physical mixed coefficient. -/
theorem mixedProductGroundCubic_dipoleQuadrupole_of_axial
    (hLow : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 = 0)
    (hL : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 ≠ 0)
    (hR : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e 2 ≠ 0) :
    Continuous Cubic ∧ IsPathConnected {p | Cubic p < 0} := by
  have hD₀ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).mpr hLow
  have hD := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hL
  have hQ := bodyFrameMixedMeanQuadrupole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hR
  have hQt := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v hv w β
  have hEq : Cubic = fun p => coulombDipoleQuadrupoleBilinear axis₀.val
      (toIsometry p.1 D₁) (rotateQuadrupole p.2 Q₂) := by
    funext ⟨U, V⟩
    rw [mixedProductGroundCubic_eq_dipoleQuadrupole_difference m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv, hD₀, map_zero, map_zero, ContinuousLinearMap.zero_apply, sub_zero]
  rw [hEq]
  exact continuous_and_isPathConnected_productDipoleQuadrupole_cubic axis₀ Q₂ hQt.1 hQt.2 hQ D₁ hD

end Ground

end Isomerization
