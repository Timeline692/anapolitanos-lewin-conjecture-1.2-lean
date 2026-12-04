import Isomerization.OctupoleDipoleAngularEigenfunction
import Isomerization.GroundMixedOctupoleDipoleConnectivity

open MeasureTheory InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem gradient_exteriorZonalCubic_sum {ι : Type*} [Fintype ι]
    (z : ι → Spatial) (c : ι → ℝ) (P : Spatial → ℝ)
    (hP : P = fun x => ∑ i, c i * rankOneOctupolePolynomial (z i) x)
    (e : Spatial) (he : e ≠ 0) :
    ∇ (exteriorHomogeneousPotential 3 P) e =
      ∑ i, c i • ∇ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (z i))) e := by
  let F (i : ι) := exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (z i))
  have hR : ContDiffAt ℝ 1 (fun x : Spatial => ‖x‖ ^ ((-7 : ℤ) : ℝ)) e :=
    (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
  have hR' : DifferentiableAt ℝ (fun x : Spatial => ‖x‖ ^ (-7 : ℤ)) e := by
    simpa only [Real.rpow_intCast] using hR.differentiableAt le_rfl
  have hF (i : ι) : DifferentiableAt ℝ (F i) e :=
    hR'.mul ((contDiff_rankOneOctupolePolynomial (z i)).differentiable (by norm_num) e)
  have hDef : exteriorHomogeneousPotential 3 P = fun x => ∑ i, c i * F i x := by
    rw [hP]
    funext x
    simp only [F, exteriorHomogeneousPotential, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hDef, gradient, fderiv_fun_sum (fun i _ => (hF i).const_mul (c i)), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [((hF i).hasFDerivAt.const_mul (c i)).fderiv, map_smul]
  rfl

private theorem labGradient_rankOneOctupole (axis₀ : UnitSpatialSphere) (U : SpatialSO3) (a : Spatial) :
    toIsometry U (∇ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) (axis axis₀ U⁻¹).val) =
      coulombQuarticDipoleFactor axis₀.val (toIsometry U a) := by
  let e := (axis axis₀ U⁻¹).val
  have he : ‖e‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using (axis axis₀ U⁻¹).property
  have hAxis : toIsometry U e = axis₀.val := congrArg Subtype.val <| calc
    axis (axis axis₀ U⁻¹) U = axis axis₀ (U * U⁻¹) := (axis_mul axis₀ U U⁻¹).symm
    _ = axis₀ := by rw [mul_inv_cancel, axis_one]
  have hEq : chargeOctupolarPolynomial (fun _ : Unit => 1) (fun _ => a) = rankOneOctupolePolynomial a := by
    funext x
    simp [chargeOctupolarPolynomial]
  have hGrad : ∇ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) e =
      coulombQuarticDipoleFactor e a := by
    simpa only [hEq, Fintype.sum_unique, one_smul] using
      gradient_exteriorChargeOctupole_eq_quarticDipoleFactor (fun _ : Unit => 1) (fun _ => a) e he
  change toIsometry U (∇ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) e) = _
  rw [hGrad]
  have hInner := (toIsometry U).inner_map_map e a
  rw [hAxis] at hInner
  simp only [coulombQuarticDipoleFactor, map_smul, map_add, hAxis, ← hInner, (toIsometry U).norm_map]

private theorem apply_toIsometry_relative (U V : SpatialSO3) (d : Spatial) :
    toIsometry U (toIsometry (U⁻¹ * V) d) = toIsometry V d := by
  change (toIsometry U * toIsometry (U⁻¹ * V)) d = _
  rw [← toIsometry_mul, mul_inv_cancel_left]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- A physical source-frame contraction of any trace-free cubic against a
dipole has both continuous orbit derivatives and weighted eigenvalue 14/3. -/
def octupoleDipole_source_coefficient_flowEigenfunction
    (axis₀ : UnitSpatialSphere) (C : SpatialSymmetricCubic) (hC : C.Tracefree)
    (d : Spatial) (J : Frames → ℝ)
    (hJ : ∀ U V, J (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 C.polynomial) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d⟫_ℝ) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3) J := by
  classical
  let h := spatialSymmetricCubic_exists_zonalOctupoleExpansion C hC
  let z := Classical.choose h
  let c := Classical.choose (Classical.choose_spec h)
  have hP := Classical.choose_spec (Classical.choose_spec h)
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have hFun : J = fun U : Frames => ∑ i, zonalOctupoleDipoleKernel axis₀.val
      (toIsometry U.1 (z i), toIsometry U.2 (c i • d)) := by
    funext U
    let E := (axis axis₀ U.1⁻¹).val
    have hEn : ‖E‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using (axis axis₀ U.1⁻¹).property
    have hE₀ : E ≠ 0 := norm_ne_zero_iff.mp (hEn.trans_ne one_ne_zero)
    calc
      _ = ⟪toIsometry U.1 (∇ (exteriorHomogeneousPotential 3 C.polynomial) E), toIsometry U.2 d⟫_ℝ := by
        rw [hJ U.1 U.2, ← apply_toIsometry_relative U.1 U.2 d, (toIsometry U.1).inner_map_map]
      _ = _ := by
        rw [gradient_exteriorZonalCubic_sum z c C.polynomial hP E hE₀, map_sum, sum_inner]
        apply Finset.sum_congr rfl
        intro i _
        simp only [map_smul, real_inner_smul_left, real_inner_smul_right, zonalOctupoleDipoleKernel]
        change c i * ⟪toIsometry U.1 (∇ (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (z i))) E),
          toIsometry U.2 d⟫_ℝ = _
        rw [labGradient_rankOneOctupole]
  rw [hFun]
  exact AngularFlowEigenfunction.sum fun i => zonalOctupoleDipole_flowEigenfunction axis₀.val (z i) (c i • d) he

private def reverseQuadrupoleAngularDirection (k : QuadrupoleAngularDirection) : QuadrupoleAngularDirection :=
  (!k.1, k.2)

private theorem swap_quadrupoleAngularFlow_mul (k : QuadrupoleAngularDirection) (t : ℝ) (U : Frames) :
    (quadrupoleAngularFlow k t * U).swap = quadrupoleAngularFlow (reverseQuadrupoleAngularDirection k) t * U.swap := by
  rcases k with ⟨b, k⟩
  cases b <;> simp [reverseQuadrupoleAngularDirection, quadrupoleAngularFlow, Prod.swap]

/-- Swapping the two labelled frames just reindexes the same weighted
rotation directions, so both orbit derivatives and eigenvalue transport. -/
def quadrupoleAngularFlowEigenfunction_swap {eigenvalue : ℝ} {f : Frames → ℝ}
    (h : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue f) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue
      (fun U : Frames => f U.swap) := by
  have hSwap : Continuous (Prod.swap : Frames → Frames) := continuous_swap
  refine ⟨fun k U => h.d₁ (reverseQuadrupoleAngularDirection k) U.swap,
    fun k U => h.d₂ (reverseQuadrupoleAngularDirection k) U.swap,
    h.continuous_f.comp hSwap, fun k => (h.continuous_d₁ _).comp hSwap,
    fun k => (h.continuous_d₂ _).comp hSwap, ?_, ?_, ?_⟩
  · intro k U
    simp only [swap_quadrupoleAngularFlow_mul]
    exact h.first _ _
  · intro k U
    simp only [swap_quadrupoleAngularFlow_mul]
    exact h.second _ _
  · intro U
    calc
      _ = ∑ k, quadrupoleAngularWeight k * h.d₂ k U.swap := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, reverseQuadrupoleAngularDirection,
          quadrupoleAngularWeight, Bool.not_true, Bool.not_false]
        exact add_comm _ _
      _ = _ := h.eigen U.swap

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
set_option maxHeartbeats 4500000 in
/-- The actual mixed quartic in the octupole–dipole branch is an eigenfunction
on the full pair of physical rotation frames. -/
def mixedProductGroundQuartic_octupoleDipole_flowEigenfunction_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ k < 3, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e k = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3) (Quartic axis₀) := by
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₁ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu
    (fun e he => hLower e he 2 (by decide))
  have hCt : (C₁).Tracefree := tracefree_mixedSpatialSymmetricCubic _ _ _
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
    (fun _ => chargeOctupoleTensor_tracefree _ _)
  exact octupoleDipole_source_coefficient_flowEigenfunction axis₀ C₁ hCt d₂ (Quartic axis₀)
    (mixedProductBodyFrameQuartic_eq_octupoleDipole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₁ hQ₁)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
/-- The same literal quartic when the second fragment supplies the octupole
has the same joint weighted eigenvalue. -/
def mixedProductGroundQuartic_dipoleOctupole_flowEigenfunction_of_axial
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ k < 3, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e k = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3) (Quartic axis₀) := by
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₂ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv
    (fun e he => hLower e he 2 (by decide))
  have hCt : (C₂).Tracefree := tracefree_mixedSpatialSymmetricCubic _ _ _
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν true Z₂ h₂ hN₂.le v hv w β)
    (fun _ => chargeOctupoleTensor_tracefree _ _)
  let E : UnitSpatialSphere := ⟨-axis₀.val, by
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using axis₀.property⟩
  let J (p : Frames) := Quartic axis₀ p.swap
  have hJ (U V : SpatialSO3) :
      J (U, V) = ⟪∇ (exteriorHomogeneousPotential 3 (C₂).polynomial) (axis E U⁻¹).val,
        toIsometry (U⁻¹ * V) d₁⟫_ℝ := by
    rw [show (axis E U⁻¹).val = -(axis axis₀ U⁻¹).val from map_neg (toIsometry U⁻¹) axis₀.val]
    exact mixedProductBodyFrameQuartic_eq_dipoleOctupole_source m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hD₂ hQ₂ V U
  have h := octupoleDipole_source_coefficient_flowEigenfunction E C₂ hCt d₁ J hJ
  simpa only [J, Prod.swap_swap] using quadrupoleAngularFlowEigenfunction_swap h

end Ensemble

end Isomerization
