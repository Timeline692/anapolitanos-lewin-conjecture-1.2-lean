import Isomerization.ProductOctupoleDipoleConnectivity
import Isomerization.GroundMixedOctupoleQuadrupoleFactorization
import Isomerization.GroundMixedOctupoleQuadrupoleHessian
import Isomerization.GroundMixedOctupoleQuadrupoleCubicMoments

open MeasureTheory InnerProductSpace MvPolynomial
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

private abbrev CubicMomentIndex := Fin 3 × Fin 3 × Fin 3

private def cubicMomentMonomial (I : CubicMomentIndex) (x : Spatial) : ℝ :=
  x I.1 * x I.2.1 * x I.2.2

private theorem cubic_polynomial_eq_coordinate_sum (C : SpatialSymmetricCubic) (x : Spatial) :
    C.polynomial x = ∑ I : CubicMomentIndex, C.slice I.1 I.2.1 I.2.2 * cubicMomentMonomial I x := by
  have h (i : Fin 3) (j k : Fin 3) := C.slice_symm i j k
  simp only [cubicMomentMonomial, SpatialSymmetricCubic.polynomial,
    SpatialSymmetricCubic.slicePolynomial, spatialQuadratic, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [h 0 1 0, h 0 2 0, h 0 2 1, h 1 1 0, h 1 2 0, h 1 2 1, h 2 1 0, h 2 2 0, h 2 2 1]
  ring

/-- The diagonal cubic of a symmetric third-order spatial moment has
an exact real homogeneous polynomial representation. -/
theorem exists_homogeneousPolynomial_spatialSymmetricCubic (A : SpatialSymmetricCubic) :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 3 ∧
      ∀ x : Spatial, p.eval (fun i => x i) = A.polynomial x := by
  let M (I : CubicMomentIndex) : MvPolynomial (Fin 3) ℝ := X I.1 * X I.2.1 * X I.2.2
  refine ⟨∑ I : CubicMomentIndex, C (A.slice I.1 I.2.1 I.2.2) * M I, ?_, ?_⟩
  · exact IsHomogeneous.sum _ _ _ fun I _ =>
      (((isHomogeneous_X ℝ I.1).mul (isHomogeneous_X ℝ I.2.1)).mul (isHomogeneous_X ℝ I.2.2)).C_mul _
  · intro x
    simp only [M, map_sum, map_mul, eval_C, eval_X, cubic_polynomial_eq_coordinate_sum, cubicMomentMonomial]

set_option maxHeartbeats 1800000 in
private theorem gradient_exteriorCubic_eq_coordinate_sum (C : SpatialSymmetricCubic)
    (e : Spatial) (he : e ≠ 0) :
    ∇ (exteriorHomogeneousPotential 3 C.polynomial) e =
      ∑ I : CubicMomentIndex, C.slice I.1 I.2.1 I.2.2 •
        ∇ (exteriorHomogeneousPotential 3 (cubicMomentMonomial I)) e := by
  let F (I : CubicMomentIndex) := exteriorHomogeneousPotential 3 (cubicMomentMonomial I)
  let c (I : CubicMomentIndex) := C.slice I.1 I.2.1 I.2.2
  have hR : ContDiffAt ℝ 1 (fun x : Spatial => ‖x‖ ^ ((-7 : ℤ) : ℝ)) e :=
    (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
  have hR' : DifferentiableAt ℝ (fun x : Spatial => ‖x‖ ^ (-7 : ℤ)) e := by
    simpa only [Real.rpow_intCast] using hR.differentiableAt le_rfl
  let L (j : Fin 3) : Spatial →L[ℝ] ℝ := EuclideanSpace.proj j
  have hP (I : CubicMomentIndex) : DifferentiableAt ℝ (cubicMomentMonomial I) e :=
    (((L I.1).differentiableAt.mul (L I.2.1).differentiableAt).mul (L I.2.2).differentiableAt)
  have hF (I : CubicMomentIndex) : DifferentiableAt ℝ (F I) e := hR'.mul (hP I)
  have hDef : exteriorHomogeneousPotential 3 C.polynomial = fun x => ∑ I, c I * F I x := by
    funext x
    simp only [F, c, exteriorHomogeneousPotential, cubic_polynomial_eq_coordinate_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hDef, gradient, fderiv_fun_sum (fun I _ => (hF I).const_mul (c I)), map_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [((hF I).hasFDerivAt.const_mul (c I)).fderiv, map_smul]
  rfl

/-- The mean cubic factor against a target dipole is the exact exterior
gradient of the mean octupole at a unit separation direction. -/
theorem integral_chargeOctupoleDipoleFactor_eq_exterior_gradient
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (q : ι → ℝ) (x : X → ι → Spatial) (f : X → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hInt : ∀ i j k, Integrable (fun a => f a * (chargeOctupoleTensor q (x a)).slice i j k) μ) :
    let G (a : X) := ∑ i, q i • coulombQuarticDipoleFactor e (x a i)
    let C := mixedSpatialSymmetricCubic μ f (fun a => chargeOctupoleTensor q (x a))
    Integrable (fun a => f a • G a) μ ∧
      (∫ a, f a • G a ∂μ) = ∇ (exteriorHomogeneousPotential 3 C.polynomial) e := by
  intro G C
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let F (I : CubicMomentIndex) (p : X) := f p * (chargeOctupoleTensor q (x p)).slice I.1 I.2.1 I.2.2
  let T (I : CubicMomentIndex) := ∇ (exteriorHomogeneousPotential 3 (cubicMomentMonomial I)) e
  have hF (I : CubicMomentIndex) : Integrable (fun p => F I p • T I) μ :=
    (hInt I.1 I.2.1 I.2.2).smul_const _
  have hEq (p : X) : f p • G p = ∑ I, F I p • T I := by
    rw [show G p = _ from (gradient_exteriorChargeOctupole_eq_quarticDipoleFactor q (x p) e he).symm,
      ← chargeOctupoleTensor_polynomial q (x p), gradient_exteriorCubic_eq_coordinate_sum _ e he₀,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun I _ => (mul_smul _ _ _).symm
  refine ⟨(integrable_finset_sum _ fun I _ => hF I).congr
    (Filter.Eventually.of_forall fun p => (hEq p).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun I _ => hF I), gradient_exteriorCubic_eq_coordinate_sum _ e he₀]
  apply Finset.sum_congr rfl
  intro I _
  rw [show C.slice I.1 I.2.1 I.2.2 = ∫ p, F I p ∂μ from slice_mixedSpatialSymmetricCubic _ _ _ _ _ _]
  exact integral_smul_const _ _

set_option maxHeartbeats 2500000 in
/-- The actual fourth-order kernel integrated against independent real charge
densities is the octupole–dipole pairing when the source mean dipole
and source mean traceless quadrupole vanish. -/
theorem chargeCrossSum_integral_independent_octupoleDipole
    {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [Fintype κ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (q : ι → ℝ) (r : κ → ℝ) (x : X → ι → Spatial) (y : Y → κ → Spatial)
    (f : X → ℝ) (g : Y → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    let D₁ (a : X) := chargeDipole q (x a)
    let D₂ (b : Y) := chargeDipole r (y b)
    let C₁ (a : X) := ∑ i, q i • coulombQuarticDipoleFactor e (x a i)
    let C₂ (b : Y) := ∑ j, r j • coulombQuarticDipoleFactor e (y b j)
    let Q₁ (a : X) := chargeQuadrupoleTensor q (x a)
    let Q₂ (b : Y) := chargeQuadrupoleTensor r (y b)
    Integrable (fun a => f a • D₁ a) μ → Integrable (fun b => g b • D₂ b) ν →
    Integrable (fun a => f a • C₁ a) μ → Integrable (fun b => g b • C₂ b) ν →
    Integrable (fun a => f a • Q₁ a) μ → Integrable (fun b => g b • Q₂ b) ν →
    (∫ a, f a • D₁ a ∂μ) = 0 → (∫ a, f a • Q₁ a ∂μ) = 0 →
    (∫ p : X × Y, chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 4) * (f p.1 * g p.2) ∂μ.prod ν) =
      ⟪∫ a, f a • C₁ a ∂μ, ∫ b, g b • D₂ b ∂ν⟫_ℝ := by
  intro D₁ D₂ C₁ C₂ Q₁ Q₂ hD₁ hD₂ hC₁ hC₂ hQ₁ hQ₂ hzD hzQ
  let L := coulombQuadrupoleBilinear e
  have hDC := integral_mixedQuintic_bilinear (innerSL ℝ) D₁ C₂ f g hD₁ hC₂
  have hCD := integral_mixedQuintic_bilinear (innerSL ℝ) C₁ D₂ f g hC₁ hD₂
  have hQQ := integral_mixedQuintic_bilinear L Q₁ Q₂ f g hQ₁ hQ₂
  have hKey (p : X × Y) : chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 4) =
      (((innerSL ℝ) (D₁ p.1) (C₂ p.2) + (innerSL ℝ) (C₁ p.1) (D₂ p.2)) +
        L (Q₁ p.1) (Q₂ p.2)) := by
    rw [chargeCrossSum_quartic_of_neutral q r (x p.1) (y p.2) e hq hr,
      chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear q r (x p.1) (y p.2) e he]
    rfl
  simp_rw [hKey, add_mul]
  let a (p : X × Y) := (innerSL ℝ) (D₁ p.1) (C₂ p.2) * (f p.1 * g p.2)
  let b (p : X × Y) := (innerSL ℝ) (C₁ p.1) (D₂ p.2) * (f p.1 * g p.2)
  let c (p : X × Y) := L (Q₁ p.1) (Q₂ p.2) * (f p.1 * g p.2)
  have ha : (∫ p, a p ∂μ.prod ν) = 0 := hDC.2.trans (by rw [hzD, map_zero]; rfl)
  have hc : (∫ p, c p ∂μ.prod ν) = 0 := hQQ.2.trans (by rw [hzQ, map_zero]; rfl)
  calc
    _ = (∫ p, (a + b) p ∂μ.prod ν) + ∫ p, c p ∂μ.prod ν := integral_add (hDC.1.add hCD.1) hQQ.1
    _ = ((∫ p, a p ∂μ.prod ν) + ∫ p, b p ∂μ.prod ν) + ∫ p, c p ∂μ.prod ν :=
      congrArg (· + ∫ p, c p ∂μ.prod ν) (integral_add hDC.1 hCD.1)
    _ = _ := by rw [ha, hc, zero_add, add_zero]; exact hCD.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4200000 in
/-- In independent body frames, the integrated physical quartic is the
mean exterior octupole gradient against the mean target dipole. The ground
state bounds give all the needed integrability. -/
theorem integral_independent_bodyFrameOctupoleDipole_of_ground
    {k l : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (s₁ s₂ : Bool)
    (Z₁ : Configuration (nuclearFragment m ν s₁)) (Z₂ : Configuration (nuclearFragment m ν s₂))
    (u : i → sobolevGraphClosure k) (v : j → sobolevGraphClosure l) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < k) (h₂ : 0 < l)
    (hN₁ : k = (nuclearFragment m ν s₁).electrons) (hN₂ : l = (nuclearFragment m ν s₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν s₁) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν s₂) Z₂ _ (v j)) :
    let f (p : Positions k) := ∑ h, α h * fragmentCoefficientDensity u (z h) p
    let g (p : Positions l) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    let q := fragmentPointCharge m ν s₁ (n := k)
    let r := fragmentPointCharge m ν s₂ (n := l)
    let x := bodyFrameChargePosition m ν s₁ Z₁ (k := k)
    let y := bodyFrameChargePosition m ν s₂ Z₂ (k := l)
    (∫ p, f p • bodyFrameChargeDipole m ν s₁ Z₁ p) = 0 →
    (∫ p, f p • bodyFrameChargeQuadrupole m ν s₁ Z₁ p) = 0 →
    (∫ p : Positions k × Positions l, chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 4) * (f p.1 * g p.2) ∂volume.prod volume) =
      ⟪∇ (exteriorHomogeneousPotential 3 (mixedSpatialSymmetricCubic volume f
        (fun p => chargeOctupoleTensor q (x p))).polynomial) e,
        ∫ p, g p • bodyFrameChargeDipole m ν s₂ Z₂ p⟫_ℝ := by
  intro f g q r x y hzD hzQ
  have hq : ∑ i, q i = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ j, r j = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  have hD₁ : Integrable (fun p => f p • bodyFrameChargeDipole m ν s₁ Z₁ p) := by
    obtain ⟨hCont, B, hB, hb⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν s₁ Z₁ k
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₁ h₁ hN₁.le u hu z α _ hCont hB 1 hb
  have hD₂ : Integrable (fun p => g p • bodyFrameChargeDipole m ν s₂ Z₂ p) := by
    obtain ⟨hCont, B, hB, hb⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν s₂ Z₂ l
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₂ h₂ hN₂.le v hv w β _ hCont hB 1 hb
  have hQ₁ : Integrable (fun p => f p • bodyFrameChargeQuadrupole m ν s₁ Z₁ p) := by
    obtain ⟨hCont, B, hB, hb⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν s₁ Z₁ k
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₁ h₁ hN₁.le u hu z α _ hCont hB 2 hb
  have hQ₂ : Integrable (fun p => g p • bodyFrameChargeQuadrupole m ν s₂ Z₂ p) := by
    obtain ⟨hCont, B, hB, hb⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν s₂ Z₂ l
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z₂ h₂ hN₂.le v hv w β _ hCont hB 2 hb
  obtain ⟨hC₁, hGrad⟩ := integral_chargeOctupoleDipoleFactor_eq_exterior_gradient volume q x f e he
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν s₁ Z₁ h₁ hN₁.le u hu z α)
  have hC₂ := (integral_chargeOctupoleDipoleFactor_eq_exterior_gradient volume r y g e he
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν s₂ Z₂ h₂ hN₂.le v hv w β)).1
  rw [← hGrad]
  exact chargeCrossSum_integral_independent_octupoleDipole q r x y f g e he hq hr
    hD₁ hD₂ hC₁ hC₂ hQ₁ hQ₂ hzD hzQ

end Isomerization
