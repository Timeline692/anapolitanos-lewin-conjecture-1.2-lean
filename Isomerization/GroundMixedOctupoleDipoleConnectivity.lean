import Isomerization.GroundMixedOctupoleDipoleFactorization
import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.RelativeFrameSublevelLift

open MeasureTheory InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

private def octupoleOppositeDirection (e : UnitSpatialSphere) : UnitSpatialSphere :=
  ⟨-e.val, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using e.property⟩

private theorem axis_octupoleOppositeDirection (e : UnitSpatialSphere) (U : SpatialSO3) :
    (axis (octupoleOppositeDirection e) U).val = -(axis e U).val :=
  map_neg (toIsometry U) e.val

private theorem continuousOn_gradient_exteriorOctupole (P : Spatial → ℝ) (hP : ContDiff ℝ 1 P) :
    ContinuousOn (∇ (exteriorHomogeneousPotential 3 P)) {x | x ≠ 0} := by
  let F := exteriorHomogeneousPotential 3 P
  have hF : ContDiffOn ℝ 1 F {x | x ≠ 0} := by
    intro x hx
    have hR : ContDiffAt ℝ 1 (fun y : Spatial => ‖y‖ ^ ((-7 : ℤ) : ℝ)) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hR' : ContDiffAt ℝ 1 (fun y : Spatial => ‖y‖ ^ (-7 : ℤ)) x := by
      simpa only [Real.rpow_intCast] using hR
    exact (hR'.mul hP.contDiffAt).contDiffWithinAt
  change ContinuousOn ((toDual ℝ Spatial).symm ∘ fderiv ℝ F) {x | x ≠ 0}
  exact (toDual ℝ Spatial).symm.continuous.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl)

set_option maxHeartbeats 2000000 in
/-- The literal source-frame contraction of a nonzero trace-free cubic and
a nonzero dipole gives a continuous coefficient and path-connected strict
attraction over the two labelled rotations. -/
theorem continuous_and_isPathConnected_of_octupoleDipole_source_coefficient
    (axis₀ : UnitSpatialSphere) (C : SpatialSymmetricCubic) (hCt : C.Tracefree) (hCn : C.Nonzero)
    (d : Spatial) (hd : d ≠ 0) (J : SpatialSO3 × SpatialSO3 → ℝ)
    (hJ : ∀ U V, J (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 C.polynomial) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d⟫_ℝ) :
    Continuous J ∧ IsPathConnected {p | J p < 0} := by
  obtain ⟨p, hp, hEval⟩ := exists_homogeneousPolynomial_spatialSymmetricCubic C
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hp
  have hDiag : (fun x : Spatial => A (fun _ => x)) = C.polynomial :=
    funext fun x => (hA x).trans (hEval x)
  have hSmooth : ContDiff ℝ 1 C.polynomial := by
    rw [← hDiag]
    exact A.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  constructor
  · let G (e : UnitSpatialSphere) := ∇ (exteriorHomogeneousPotential 3 C.polynomial) e.val
    have hG : Continuous G := by
      refine (continuousOn_gradient_exteriorOctupole C.polynomial hSmooth).comp_continuous continuous_subtype_val ?_
      intro e
      have h : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
      exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    let D (W : SpatialSO3) := toIsometry W d
    have hPair : Continuous (fun W : SpatialSO3 => (W, d)) :=
      continuous_id.prodMk continuous_const
    have hD : Continuous D := by
      change Continuous ((fun p : SpatialSO3 × Spatial => toIsometry p.1 p.2) ∘
        (fun W : SpatialSO3 => (W, d)))
      exact continuous_action.comp hPair
    let K (p : UnitSpatialSphere × SpatialSO3) := ⟪G p.1, D p.2⟫_ℝ
    have hK : Continuous K := Continuous.inner (𝕜 := ℝ)
      (hG.comp continuous_fst) (hD.comp continuous_snd)
    have hFormula : J = K ∘ relativeFrameAngles axis₀ := funext fun p => hJ p.1 p.2
    rw [hFormula]
    exact hK.comp (continuous_relativeFrameAngles axis₀)
  · have hdPos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let δ : UnitSpatialSphere := ⟨‖d‖⁻¹ • d, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hdPos.ne']⟩
    have hScale : d = ‖d‖ • δ.val := by
      change d = ‖d‖ • (‖d‖⁻¹ • d)
      rw [smul_smul, mul_inv_cancel₀ hdPos.ne', one_smul]
    have hN : (fun x : Spatial => A (fun _ => x)) ≠ 0 := hDiag ▸ C.polynomial_ne_zero hCn
    have hTrace (x : Spatial) : (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0 := by
      rw [hDiag]
      exact C.trace_spatialHessianMatrix_polynomial hCt x
    have hPath := isPathConnected_dipoleFrames_exteriorHarmonicTensor A hN hTrace axis₀ δ
    dsimp only at hPath
    rw [hDiag] at hPath
    convert hPath using 1
    ext ⟨U, V⟩
    have hAxis : axis (axis δ (U⁻¹ * V)) U = axis δ V := by
      rw [← axis_mul, mul_inv_cancel_left]
    have hTarget : toIsometry (U⁻¹ * V) d = ‖d‖ • (axis δ (U⁻¹ * V)).val := by
      change toIsometry (U⁻¹ * V) d = ‖d‖ • toIsometry (U⁻¹ * V) δ.val
      rw [← map_smul]
      exact congrArg (fun x => toIsometry (U⁻¹ * V) x) hScale
    have hPairing :
        J (U, V) = ‖d‖ * ⟪toIsometry U (∇ (exteriorHomogeneousPotential 3 C.polynomial) (axis axis₀ U⁻¹).val),
          (axis δ V).val⟫_ℝ := by
      rw [hJ, hTarget, real_inner_smul_right, ← congrArg Subtype.val hAxis]
      rw [show (axis (axis δ (U⁻¹ * V)) U).val =
        toIsometry U (axis δ (U⁻¹ * V)).val from rfl, (toIsometry U).inner_map_map]
    simp only [Set.mem_setOf_eq, hPairing]
    constructor
    · intro h
      by_contra! hNonneg
      exact (not_lt_of_ge (mul_nonneg hdPos.le hNonneg)) h
    · exact mul_neg_of_pos_of_neg hdPos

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
local notation "C₁" => mixedSpatialSymmetricCubic volume f₁ (fun x : Positions S.card =>
  chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x))
local notation "C₂" => mixedSpatialSymmetricCubic volume f₂ (fun x : Positions (n - S.card) =>
  chargeOctupoleTensor (fragmentPointCharge m ν true) (bodyFrameChargePosition m ν true Z₂ x))
local notation "d₁" => (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x)
local notation "d₂" => (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x)
local notation "Quartic" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 4

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
/-- When the left fragment provides the cubic source, the literal
fourth coefficient is the exterior octupole gradient and relative dipole. -/
theorem mixedProductBodyFrameQuartic_eq_octupoleDipole_source
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hD₁ : d₁ = 0) (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0)
    (U V : SpatialSO3) :
    Quartic axis₀ (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 (C₁).polynomial) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d₂⟫_ℝ := by
  let E := (axis axis₀ U⁻¹).val
  let W := U⁻¹ * V
  let Z := rotateConfiguration m₂ (toIsometry W) Z₂
  let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry W) (v j)
  have he : ‖E‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using (axis axis₀ U⁻¹).property
  have hvr (j : j) : IsClosedFragmentGroundMinimizer m₂ Z _ (vr j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ (toIsometry W) (v j) (hv j)
  calc
    _ = _ := mixedProductBodyFrameCoefficient_eq_left_source_integral m ν Z₁ Z₂ S u v z w α β 4 axis₀
      h₁ h₂ hN₁.le hN₂.le hu hv U V
    _ = _ := integral_independent_bodyFrameOctupoleDipole_of_ground m ν false true Z₁ Z u vr z w α β
      E he h₁ h₂ hN₁ hN₂ hu hvr hD₁ hQ₁
    _ = _ := congrArg (fun d => ⟪∇ (exteriorHomogeneousPotential 3 (C₁).polynomial) E, d⟫_ℝ)
      (bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β W).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
/-- When the right fragment provides the cubic source, the same literal
coefficient has the source-frame contraction at the opposite direction. -/
theorem mixedProductBodyFrameQuartic_eq_dipoleOctupole_source
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hD₂ : d₂ = 0) (hQ₂ : (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x) = 0)
    (U V : SpatialSO3) :
    Quartic axis₀ (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 (C₂).polynomial) (-(axis axis₀ V⁻¹).val),
      toIsometry (V⁻¹ * U) d₁⟫_ℝ := by
  let E := -(axis axis₀ V⁻¹).val
  let W := V⁻¹ * U
  let Z := rotateConfiguration m₁ (toIsometry W) Z₁
  let ur (i : i) := rotateClosedForm S.card (toIsometry W) (u i)
  have he : ‖E‖ = 1 := by simpa only [E, norm_neg, Metric.mem_sphere, dist_zero_right] using (axis axis₀ V⁻¹).property
  have hur (i : i) : IsClosedFragmentGroundMinimizer m₁ Z _ (ur i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ (toIsometry W) (u i) (hu i)
  calc
    _ = _ := mixedProductBodyFrameCoefficient_eq_right_source_integral m ν Z₁ Z₂ S u v z w α β 4 axis₀
      h₁ h₂ hN₁.le hN₂.le hu hv U V
    _ = _ := integral_independent_bodyFrameOctupoleDipole_of_ground m ν true false Z₂ Z v ur w z β α
      E he h₂ h₁ hN₂ hN₁ hv hur hD₂ hQ₂
    _ = _ := congrArg (fun d => ⟪∇ (exteriorHomogeneousPotential 3 (C₂).polynomial) E, d⟫_ℝ)
      (bodyFrameMixedDipoleQuadrupole_rotate m ν false Z₁ h₁ hN₁.le u hu z α W).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5500000 in
/-- The axial rank-three and rank-one witnesses of the two neutral
ground ensembles yield the physical quartic sign topology in their order. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuartic_octupoleDipole_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ k < 3, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e k = 0)
    (hOct : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 3 ≠ 0)
    (hDip : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 ≠ 0) :
    Continuous (Quartic axis₀) ∧ IsPathConnected {p | Quartic axis₀ p < 0} := by
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₁ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu
    (fun e he => hLower e he 2 (by decide))
  have hC := bodyFrameMixedMeanOctupole_nonzero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hOct
  have hD₂ := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hDip
  have hCt : (C₁).Tracefree := tracefree_mixedSpatialSymmetricCubic _ _ _
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
    (fun _ => chargeOctupoleTensor_tracefree _ _)
  exact continuous_and_isPathConnected_of_octupoleDipole_source_coefficient axis₀ C₁ hCt hC d₂ hD₂
    (Quartic axis₀) (mixedProductBodyFrameQuartic_eq_octupoleDipole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₁ hQ₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5500000 in
/-- The reversed axial rank-one and rank-three witnesses yield continuity
and strict negative path connectivity for the same original labelled quartic. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuartic_dipoleOctupole_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ k < 3, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e k = 0)
    (hDip : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 ≠ 0)
    (hOct : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 3 ≠ 0) :
    Continuous (Quartic axis₀) ∧ IsPathConnected {p | Quartic axis₀ p < 0} := by
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₂ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv
    (fun e he => hLower e he 2 (by decide))
  have hC := bodyFrameMixedMeanOctupole_nonzero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hOct
  have hD₁ := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hDip
  have hCt : (C₂).Tracefree := tracefree_mixedSpatialSymmetricCubic _ _ _
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
    (fun _ => chargeOctupoleTensor_tracefree _ _)
  let J (p : SpatialSO3 × SpatialSO3) := Quartic axis₀ p.swap
  have hJ (U V : SpatialSO3) :
      J (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 (C₂).polynomial) (axis (octupoleOppositeDirection axis₀) U⁻¹).val,
        toIsometry (U⁻¹ * V) d₁⟫_ℝ := by
    rw [axis_octupoleOppositeDirection]
    exact mixedProductBodyFrameQuartic_eq_dipoleOctupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₂ hQ₂ V U
  obtain ⟨hContinuous, hPath⟩ := continuous_and_isPathConnected_of_octupoleDipole_source_coefficient
    (octupoleOppositeDirection axis₀) C₂ hCt hC d₁ hD₁ J hJ
  refine ⟨?_, ?_⟩
  · have hSwap : Continuous (Prod.swap : SpatialSO3 × SpatialSO3 → SpatialSO3 × SpatialSO3) := continuous_swap
    simpa only [Function.comp_def, J, Prod.swap_swap] using hContinuous.comp hSwap
  · have hSet : Prod.swap '' {p | J p < 0} = {p | Quartic axis₀ p < 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨p.swap, by simpa only [J, Set.mem_setOf_eq, Prod.swap_swap] using hp, Prod.swap_swap p⟩
    exact hSet ▸ hPath.image continuous_swap

end Ensemble

end Isomerization
