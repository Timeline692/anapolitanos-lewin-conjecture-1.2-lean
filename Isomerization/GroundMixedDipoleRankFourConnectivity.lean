import Isomerization.GroundMixedRankFourDipoleConnectivity
import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.GroundMixedQuinticRightSource

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

private def reverseRankFourDirection (e : UnitSpatialSphere) : UnitSpatialSphere :=
  ⟨-e.val, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using e.property⟩

private theorem axis_reverseRankFourDirection (e : UnitSpatialSphere) (V : SpatialSO3) :
    (axis (reverseRankFourDirection e) V).val = -(axis e V).val :=
  map_neg (toIsometry V) e.val

/-- Exchanging the roles of the two labelled rotations preserves continuity
and path connectivity of the strict negative coefficient set. -/
theorem continuous_and_isPathConnected_of_dipoleRankFour_source_coefficient
    (axis₀ : UnitSpatialSphere) (P : Spatial → ℝ)
    (hP : ∃ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 4 ∧ ∀ x : Spatial, p.eval (fun i => x i) = P x)
    (hTrace : ∀ x, (spatialHessianMatrix P x).trace = 0) (hPn : P ≠ 0)
    (d : Spatial) (hd : d ≠ 0) (J : SpatialSO3 × SpatialSO3 → ℝ)
    (hJ : ∀ U V, J (U, V) =
      ⟪∇ (exteriorHomogeneousPotential 4 P) (axis axis₀ V⁻¹).val, toIsometry (V⁻¹ * U) d⟫_ℝ) :
    Continuous J ∧ IsPathConnected {p | J p < 0} := by
  let F (p : SpatialSO3 × SpatialSO3) := J p.swap
  have hF (U V : SpatialSO3) :
      F (U, V) = ⟪∇ (exteriorHomogeneousPotential 4 P) (axis axis₀ U⁻¹).val,
        toIsometry (U⁻¹ * V) d⟫_ℝ := hJ V U
  have hPath := isPathConnected_of_rankFourDipole_source_coefficient axis₀ P hP hTrace hPn d hd F hF
  obtain ⟨p, hp, hEval⟩ := hP
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hp
  have hDiag : (fun x : Spatial => A (fun _ => x)) = P := funext fun x => (hA x).trans (hEval x)
  have hSmooth : ContDiff ℝ 1 P := by
    rw [← hDiag]
    exact A.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have hContinuous := continuous_of_rankFourDipole_source_coefficient axis₀ P hSmooth d F hF
  refine ⟨?_, ?_⟩
  · have hSwap : Continuous (Prod.swap : SpatialSO3 × SpatialSO3 → SpatialSO3 × SpatialSO3) := continuous_swap
    simpa only [Function.comp_def, F, Prod.swap_swap] using hContinuous.comp hSwap
  · have hSet : Prod.swap '' {p | F p < 0} = {p | J p < 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨p.swap, by simpa only [F, Set.mem_setOf_eq, Prod.swap_swap] using hp, Prod.swap_swap p⟩
    exact hSet ▸ hPath.image continuous_swap

private theorem continuous_bodyFrameChargePosition_dipoleRankFour (m : Molecule)
    (ν : Fin m.nuclei → Bool) (b : Bool) (Z : Configuration (nuclearFragment m ν b))
    {k : ℕ} (l : FragmentChargeIndex m ν b k) :
    Continuous (fun x : Positions k => bodyFrameChargePosition m ν b Z x l) := by
  cases l with
  | inl l => exact continuous_const
  | inr l => exact continuous_apply l

private theorem measurable_mixedFragmentDensity_dipoleRankFour
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (u : i → sobolevGraphClosure k) (z : a → i → ℂ) (α : a → ℝ) :
    Measurable (fun p : Positions k => ∑ h, α h * fragmentCoefficientDensity u (z h) p) := by
  refine Finset.measurable_sum _ fun h _ => measurable_const.mul ?_
  unfold fragmentCoefficientDensity
  exact Finset.measurable_sum _ fun s _ =>
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Lp.stronglyMeasurable ((u i).val (s, none))).measurable).norm.pow_const 2

section Ensemble

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "cubic₂" => (fun x : Positions (n - S.card) =>
  chargeOctupoleTensor (fragmentPointCharge m ν true) (bodyFrameChargePosition m ν true Z₂ x))
local notation "P₂" => mixedChargeHexadecapolarPolynomial volume (fragmentPointCharge m ν true)
  (bodyFrameChargePosition m ν true Z₂ (k := n - S.card)) f₂
local notation "d₁" => (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x)
local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
/-- The same physical fifth coefficient in the body frame of the second,
quartic source contracts its exterior gradient against the first dipole. -/
theorem mixedProductBodyFrameQuintic_eq_dipoleRankFour_source
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC₂ : (mixedSpatialSymmetricCubic volume f₂ cubic₂).polynomial = 0)
    (hD₂ : (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hQ₂ : (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x) = 0)
    (U V : SpatialSO3) :
    Quintic axis₀ (U, V) = ⟪∇ (exteriorHomogeneousPotential 4 P₂) (axis (reverseRankFourDirection axis₀) V⁻¹).val,
      toIsometry (V⁻¹ * U) d₁⟫_ℝ := by
  let E := axis (reverseRankFourDirection axis₀) V⁻¹
  let W := V⁻¹ * U
  let Z := rotateConfiguration m₁ (toIsometry W) Z₁
  let ur (i : i) := rotateClosedForm S.card (toIsometry W) (u i)
  let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity ur (z h) x
  let q : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let r : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let x := bodyFrameChargePosition m ν true Z₂ (k := n - S.card)
  let y := bodyFrameChargePosition m ν false Z (k := S.card)
  have he : ‖E.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using E.property
  have hur (i : i) : IsClosedFragmentGroundMinimizer m₁ Z _ (ur i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ (toIsometry W) (u i) (hu i)
  have hq : ∑ l, q l = 0 := by simp only [q, fragmentPointCharge_sum, hN₂, sub_self]
  have hr : ∑ l, r l = 0 := by simp only [r, fragmentPointCharge_sum, hN₁, sub_self]
  have hIntD₁ : Integrable (fun p => f p • bodyFrameChargeDipole m ν false Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z h₁ hN₁.le ur hur z α _ hCont hB 1 hGrowth
  have hIntD₂ : Integrable (fun p => f₂ p • bodyFrameChargeDipole m ν true Z₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z₂ h₂ hN₂.le v hv w β _ hCont hB 1 hGrowth
  have hIntQ₁ : Integrable (fun p => f p • bodyFrameChargeQuadrupole m ν false Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z h₁ hN₁.le ur hur z α _ hCont hB 2 hGrowth
  have hIntQ₂ : Integrable (fun p => f₂ p • bodyFrameChargeQuadrupole m ν true Z₂ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z₂ h₂ hN₂.le v hv w β _ hCont hB 2 hGrowth
  obtain ⟨hIntC₂, hGrad⟩ := integral_chargeRankFourDipoleFactor_eq_exterior_gradient volume q x f₂
    (fun l => (continuous_bodyFrameChargePosition_dipoleRankFour m ν true Z₂ l).measurable)
    (measurable_mixedFragmentDensity_dipoleRankFour v w β)
    (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν true Z₂ h₂ hN₂.le v hv w β) E.val he
  have hIntC₁ := (integral_chargeRankFourDipoleFactor_eq_exterior_gradient volume r y f
    (fun l => (continuous_bodyFrameChargePosition_dipoleRankFour m ν false Z l).measurable)
    (measurable_mixedFragmentDensity_dipoleRankFour ur z α)
    (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν false Z h₁ hN₁.le ur hur z α) E.val he).1
  obtain ⟨hIntO₂, hMeanO₂⟩ := integral_chargeOctupoleSourceTensor_eq_halfHessian volume q x f₂ E.val he
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
  have hZeroO₂ : (∫ p, f₂ p • ∑ l, q l • coulombOctupoleSourceTensor E.val (x p l)) = 0 := by
    have hZero : exteriorHomogeneousPotential 3 (0 : Spatial → ℝ) = 0 := by
      funext x
      exact mul_zero _
    have hHess : spatialHessianMatrix (0 : Spatial → ℝ) E.val = 0 := by
      apply (spatialHessianMatrix_eq_zero_iff _ _).mpr
      simp
    rw [hMeanO₂, hC₂, hZero, hHess, smul_zero]
  have hIntO₁ := integrable_mixedOctupoleSourceTensor_of_ground m ν false Z h₁ hN₁.le ur hur z α E.val
  have hCov := (bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α W).1
  calc
    _ = ∫ p : Positions (n - S.card) × Positions S.card,
        chargeCrossSum q r (fun i j => coulombMultipoleCoeff E.val (y p.2 j - x p.1 i) 5) *
          (f₂ p.1 * f p.2) ∂volume.prod volume := by
      rw [show E.val = -(axis axis₀ V⁻¹).val from axis_reverseRankFourDirection axis₀ V⁻¹]
      exact mixedProductBodyFrameQuintic_eq_right_source_integral m ν Z₁ Z₂ S u v z w α β axis₀
        h₁ h₂ hN₁.le hN₂.le hu hv U V
    _ = ⟪∫ p, f₂ p • ∑ l, q l • coulombRankFourDipoleFactor E.val (x p l),
        ∫ p, f p • bodyFrameChargeDipole m ν false Z p⟫_ℝ :=
      chargeCrossSum_integral_independent_rankFourDipole q r x y f₂ f E.val he hq hr
        hIntD₂ hIntD₁ hIntC₂ hIntC₁ hIntQ₂ hIntQ₁ hIntO₂ hIntO₁ hD₂ hQ₂ hZeroO₂
    _ = _ := congrArg₂ (fun g d => ⟪g, d⟫_ℝ) hGrad hCov

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
/-- With the source quartic on the second fragment, the original labelled
physical fifth coefficient is continuous and has path-connected strict negativity. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuintic_dipoleRankFour
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC₂ : (mixedSpatialSymmetricCubic volume f₂ cubic₂).polynomial = 0)
    (hD₂ : (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hQ₂ : (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x) = 0)
    (hP₂ : P₂ ≠ 0) (hd₁ : d₁ ≠ 0) :
    Continuous (Quintic axis₀) ∧ IsPathConnected {p | Quintic axis₀ p < 0} := by
  obtain ⟨p, hp, hEval, hTrace⟩ := exists_mixedChargeHexadecapolarMvPolynomial volume
    (fragmentPointCharge m ν true) (bodyFrameChargePosition m ν true Z₂ (k := n - S.card)) f₂
    (fun l => (continuous_bodyFrameChargePosition_dipoleRankFour m ν true Z₂ l).measurable)
    (measurable_mixedFragmentDensity_dipoleRankFour v w β)
    (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
  exact continuous_and_isPathConnected_of_dipoleRankFour_source_coefficient (reverseRankFourDirection axis₀)
    P₂ ⟨p, hp, hEval⟩ hTrace hP₂ d₁ hd₁ (Quintic axis₀)
    (mixedProductBodyFrameQuintic_eq_dipoleRankFour_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hC₂ hD₂ hQ₂)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- The axial witnesses selecting ranks one and four yield the continuity
and strict-negative orientation topology of the original coefficient. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuintic_dipoleRankFour_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ k < 4, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e k = 0)
    (hDipole : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 ≠ 0)
    (hRankFour : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 4 ≠ 0) :
    let P := Quintic axis₀
    Continuous P ∧ IsPathConnected {p | P p < 0} := by
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₂ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv
    (fun e he => hLower e he 2 (by decide))
  have hC₂ := bodyFrameMixedMeanOctupole_eq_zero_of_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv
    (fun e he => hLower e he 3 (by decide))
  have hP₂ := bodyFrameMixedChargeHexadecapolarPolynomial_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hRankFour
  have hD₁ := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hDipole
  exact continuous_and_isPathConnected_mixedProductGroundQuintic_dipoleRankFour m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hC₂ hD₂ hQ₂ hP₂ hD₁

end Ensemble

end Isomerization
