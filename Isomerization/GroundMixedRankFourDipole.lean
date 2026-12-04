import Isomerization.CoulombRankFourDipole
import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.GroundMixedOctupoleQuadrupoleFactorization
import Isomerization.GroundMixedOctupoleQuadrupoleHessian

open MeasureTheory InnerProductSpace MvPolynomial
open scoped BigOperators ComplexConjugate Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def quarticAxialDegree (j : Fin 3) : ℕ := ![4, 2, 0] j
private abbrev QuarticTerm := Σ j : Fin 3, Fin (quarticAxialDegree j) → Fin 3

private def quarticLegendreCoefficient (j : Fin 3) : ℝ := ![35 / 8, -30 / 8, 3 / 8] j

private def quarticDisplacement (t : QuarticTerm) (a : Spatial) : ℝ :=
  (∏ i, a (t.2 i)) * (‖a‖ ^ 2) ^ t.1.val

private def quarticAngularTerm (t : QuarticTerm) (e : Spatial) : ℝ :=
  quarticLegendreCoefficient t.1 * quarticDisplacement t e

private theorem coulombDirectionReal_four_eq_cartesian (a e : Spatial) :
    coulombDirectionReal a 4 e = ∑ t : QuarticTerm, quarticDisplacement t a * quarticAngularTerm t e := by
  have hRank (j : Fin 3) :
      (∑ t : Fin (quarticAxialDegree j) → Fin 3,
        quarticDisplacement ⟨j, t⟩ a * quarticAngularTerm ⟨j, t⟩ e) =
      quarticLegendreCoefficient j * ⟪a, e⟫_ℝ ^ quarticAxialDegree j *
        (‖a‖ ^ 2 * ‖e‖ ^ 2) ^ j.val := by
    have hInner : ⟪a, e⟫_ℝ = ∑ i, a i * e i := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rfl
    rw [hInner, Fintype.sum_pow]
    simp only [quarticDisplacement, quarticAngularTerm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_mul_distrib, mul_pow]
    ring
  rw [Fintype.sum_sigma]
  simp_rw [hRank]
  rw [Fin.sum_univ_three]
  change (35 / 8 : ℝ) * ⟪a, e⟫_ℝ ^ 4 + (-30 / 8) * (⟪a, e⟫_ℝ ^ 2 * (‖a‖ ^ 2 * ‖e‖ ^ 2)) +
    (3 / 8) * (‖a‖ ^ 2 * ‖e‖ ^ 2) ^ 2 = _
  simp [quarticLegendreCoefficient, quarticAxialDegree]
  ring

private theorem contDiff_quarticAngularTerm (t : QuarticTerm) : ContDiff ℝ 2 (quarticAngularTerm t) := by
  classical
  have hProd (s : Finset (Fin (quarticAxialDegree t.1))) :
      ContDiff ℝ 2 (fun x : Spatial => ∏ i ∈ s, x (t.2 i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (EuclideanSpace.proj (t.2 i)).contDiff.mul ih
  exact contDiff_const.mul ((hProd Finset.univ).mul ((contDiff_norm_sq ℝ).pow _))

private theorem continuous_quarticDisplacement (t : QuarticTerm) : Continuous (quarticDisplacement t) :=
  (continuous_finset_prod _ fun i _ => (EuclideanSpace.proj (t.2 i)).continuous).mul
    ((continuous_norm.pow 2).pow _)

private theorem norm_quarticDisplacement_le (t : QuarticTerm) (a : Spatial) :
    ‖quarticDisplacement t a‖ ≤ ‖a‖ ^ 4 := by
  have hDeg (j : Fin 3) : quarticAxialDegree j + 2 * j.val = 4 := by
    fin_cases j <;> rfl
  unfold quarticDisplacement
  rw [norm_mul, norm_prod, norm_pow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (∏ _ : Fin (quarticAxialDegree t.1), ‖a‖) * (‖a‖ ^ 2) ^ t.1.val :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => PiLp.norm_apply_le a (t.2 i))) (by positivity)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, hDeg]

/-- The homogeneous quartic of an averaged signed charge distribution. -/
def mixedChargeHexadecapolarPolynomial {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (q : ι → ℝ) (a : X → ι → Spatial) (f : X → ℝ) (e : Spatial) : ℝ :=
  ∫ p, f p * chargeHexadecapolarPolynomial q (a p) e ∂μ

private theorem chargeHexadecapolarPolynomial_eq_sum {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (a : ι → Spatial) (e : Spatial) :
    chargeHexadecapolarPolynomial q a e =
      ∑ t : QuarticTerm, (∑ i, q i * quarticDisplacement t (a i)) * quarticAngularTerm t e := by
  simp only [chargeHexadecapolarPolynomial, coulombDirectionReal_four_eq_cartesian, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem integrable_quarticWeightedCoefficient {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (q : ι → ℝ) (a : X → ι → Spatial) (f : X → ℝ)
    (ha : ∀ i, Measurable (fun p => a p i)) (hf : Measurable f)
    (hMoment : ∀ i, Integrable (fun p => ‖f p‖ * ‖a p i‖ ^ 4) μ) (t : QuarticTerm) :
    Integrable (fun p => f p * ∑ i, q i * quarticDisplacement t (a p i)) μ := by
  simp only [Finset.mul_sum]
  refine integrable_finset_sum _ fun i _ => ?_
  have hBase : Integrable (fun p => f p * quarticDisplacement t (a p i)) μ := by
    apply (hMoment i).mono' ((hf.mul ((continuous_quarticDisplacement t).measurable.comp (ha i))).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun p => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_quarticDisplacement_le t (a p i)) (norm_nonneg _)
  simpa only [mul_left_comm] using hBase.const_mul (q i)

private theorem gradient_exterior_quartic_sum {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (P : ι → Spatial → ℝ) (hP : ∀ i, ContDiff ℝ 2 (P i))
    (e : Spatial) (he : e ≠ 0) :
    ∇ (exteriorHomogeneousPotential 4 (fun x => ∑ i, c i * P i x)) e =
      ∑ i, c i • ∇ (exteriorHomogeneousPotential 4 (P i)) e := by
  let F (i : ι) := exteriorHomogeneousPotential 4 (P i)
  have hF (i : ι) : DifferentiableAt ℝ (F i) e := by
    have hR : ContDiffAt ℝ 1 (fun x : Spatial => ‖x‖ ^ ((-9 : ℤ) : ℝ)) e :=
      (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
    have hR' : DifferentiableAt ℝ (fun x : Spatial => ‖x‖ ^ (-9 : ℤ)) e := by
      simpa only [Real.rpow_intCast] using hR.differentiableAt le_rfl
    exact hR'.mul ((hP i).differentiable (by norm_num) e)
  have hDef : exteriorHomogeneousPotential 4 (fun x => ∑ i, c i * P i x) =
      fun x => ∑ i, c i * F i x := by
    funext x
    simp only [F, exteriorHomogeneousPotential, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply (toDual ℝ Spatial).injective
  ext v
  rw [hDef, gradient, LinearIsometryEquiv.apply_symm_apply,
    fderiv_fun_sum (fun i _ => (hF i).const_mul (c i))]
  simp only [ContinuousLinearMap.sum_apply, toDual_apply, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [((hF i).hasFDerivAt.const_mul (c i)).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ← toDual_apply, gradient, LinearIsometryEquiv.apply_symm_apply]

/-- The mean quintic dipole kernel is the gradient of the exterior harmonic
quartic of the same averaged source charge distribution. -/
theorem integral_chargeRankFourDipoleFactor_eq_exterior_gradient
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (q : ι → ℝ) (a : X → ι → Spatial) (f : X → ℝ)
    (ha : ∀ i, Measurable (fun p => a p i)) (hf : Measurable f)
    (hMoment : ∀ i, Integrable (fun p => ‖f p‖ * ‖a p i‖ ^ 4) μ)
    (e : Spatial) (he : ‖e‖ = 1) :
    let G (p : X) := ∑ i, q i • coulombRankFourDipoleFactor e (a p i)
    Integrable (fun p => f p • G p) μ ∧
      (∫ p, f p • G p ∂μ) =
        ∇ (exteriorHomogeneousPotential 4 (mixedChargeHexadecapolarPolynomial μ q a f)) e := by
  intro G
  let F (t : QuarticTerm) (p : X) := f p * ∑ i, q i * quarticDisplacement t (a p i)
  let T (t : QuarticTerm) := ∇ (exteriorHomogeneousPotential 4 (quarticAngularTerm t)) e
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hF (t : QuarticTerm) : Integrable (F t) μ := integrable_quarticWeightedCoefficient μ q a f ha hf hMoment t
  have hEq (p : X) : f p • G p = ∑ t : QuarticTerm, F t p • T t := by
    rw [show G p = _ from (gradient_exteriorChargeRankFour_eq_quinticDipoleFactor q (a p) e he).symm,
      funext (chargeHexadecapolarPolynomial_eq_sum q (a p)),
      gradient_exterior_quartic_sum _ _ contDiff_quarticAngularTerm e he₀, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_smul _ _ _).symm
  have hMix : mixedChargeHexadecapolarPolynomial μ q a f =
      fun e => ∑ t : QuarticTerm, (∫ p, F t p ∂μ) * quarticAngularTerm t e := by
    funext x
    have hPF (p : X) : f p * chargeHexadecapolarPolynomial q (a p) x =
        ∑ t : QuarticTerm, F t p * quarticAngularTerm t x := by
      rw [chargeHexadecapolarPolynomial_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
    simp only [mixedChargeHexadecapolarPolynomial, hPF]
    rw [integral_finset_sum _ (fun t _ => (hF t).mul_const _)]
    exact Finset.sum_congr rfl fun t _ => integral_mul_const _ _
  have hInt (t : QuarticTerm) : Integrable (fun p => F t p • T t) μ := (hF t).smul_const _
  refine ⟨(integrable_finset_sum _ fun t _ => hInt t).congr
    (Filter.Eventually.of_forall fun p => (hEq p).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun t _ => hInt t), hMix,
    gradient_exterior_quartic_sum _ _ contDiff_quarticAngularTerm e he₀]
  exact Finset.sum_congr rfl fun t _ => integral_smul_const _ _

private def quarticAngularMvPolynomial (t : QuarticTerm) : MvPolynomial (Fin 3) ℝ :=
  C (quarticLegendreCoefficient t.1) * ((∏ i, X (t.2 i)) * (∑ i : Fin 3, X i ^ 2) ^ t.1.val)

private theorem quarticAngularMvPolynomial_isHomogeneous (t : QuarticTerm) :
    (quarticAngularMvPolynomial t).IsHomogeneous 4 := by
  have hDeg (j : Fin 3) : quarticAxialDegree j + 2 * j.val = 4 := by
    fin_cases j <;> rfl
  have hSquare : (∑ i : Fin 3, X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2
  have hProd : (∏ i, (X (R := ℝ) (t.2 i))).IsHomogeneous (quarticAxialDegree t.1) := by
    have h' := IsHomogeneous.prod Finset.univ (fun i => X (R := ℝ) (t.2 i)) (fun _ => 1)
      (fun i _ => isHomogeneous_X ℝ (t.2 i))
    simpa using h'
  have h := (hProd.mul (hSquare.pow t.1.val)).C_mul (quarticLegendreCoefficient t.1)
  rwa [hDeg t.1] at h

private theorem eval_quarticAngularMvPolynomial (t : QuarticTerm) (e : Spatial) :
    (quarticAngularMvPolynomial t).eval (fun i => e i) = quarticAngularTerm t e := by
  have hNorm : (∑ i : Fin 3, e i ^ 2) = ‖e‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [quarticAngularMvPolynomial, quarticAngularTerm, quarticDisplacement, map_mul,
    eval_C, map_prod, eval_X, map_pow, map_sum, hNorm]

/-- The mixed source profile is the diagonal of a real harmonic
homogeneous polynomial of degree four, before exterior extension. -/
theorem exists_mixedChargeHexadecapolarMvPolynomial
    {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (q : ι → ℝ) (a : X → ι → Spatial) (f : X → ℝ)
    (ha : ∀ i, Measurable (fun p => a p i)) (hf : Measurable f)
    (hMoment : ∀ i, Integrable (fun p => ‖f p‖ * ‖a p i‖ ^ 4) μ) :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 4 ∧
      (∀ e : Spatial, p.eval (fun i => e i) = mixedChargeHexadecapolarPolynomial μ q a f e) ∧
      ∀ e, (spatialHessianMatrix (mixedChargeHexadecapolarPolynomial μ q a f) e).trace = 0 := by
  let F (t : QuarticTerm) (p : X) := f p * ∑ i, q i * quarticDisplacement t (a p i)
  have hF (t : QuarticTerm) : Integrable (F t) μ := integrable_quarticWeightedCoefficient μ q a f ha hf hMoment t
  have hPF (p : X) (x : Spatial) : f p * chargeHexadecapolarPolynomial q (a p) x =
      ∑ t : QuarticTerm, F t p * quarticAngularTerm t x := by
    rw [chargeHexadecapolarPolynomial_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  let p : MvPolynomial (Fin 3) ℝ := ∑ t : QuarticTerm, C (∫ x, F t x ∂μ) * quarticAngularMvPolynomial t
  refine ⟨p, IsHomogeneous.sum _ _ _ fun t _ => (quarticAngularMvPolynomial_isHomogeneous t).C_mul _, ?_, ?_⟩
  · intro x
    simp only [p, map_sum, map_mul, eval_C, eval_quarticAngularMvPolynomial, mixedChargeHexadecapolarPolynomial, hPF]
    rw [integral_finset_sum _ (fun t _ => (hF t).mul_const _)]
    exact Finset.sum_congr rfl fun t _ => (integral_mul_const _ _).symm
  · intro x
    have hProfile : mixedChargeHexadecapolarPolynomial μ q a f =
        fun y => ∫ p, ∑ t : QuarticTerm, F t p * quarticAngularTerm t y ∂μ := by
      funext y
      exact integral_congr_ae (Filter.Eventually.of_forall fun p => hPF p y)
    rw [hProfile, trace_hessian_integral_separated μ quarticAngularTerm F contDiff_quarticAngularTerm hF x]
    have hOne (p : X) :
        (spatialHessianMatrix (fun y => ∑ t : QuarticTerm, F t p * quarticAngularTerm t y) x).trace = 0 := by
      obtain ⟨A, hA, hTrace⟩ := chargeHexadecapolarPolynomial_is_diagonal_harmonic_tensor q (a p)
      have hSmooth : ContDiff ℝ 2 (chargeHexadecapolarPolynomial q (a p)) := by
        unfold chargeHexadecapolarPolynomial
        exact ContDiff.sum fun i _ => contDiff_const.mul (contDiff_coulombDirectionReal (a p i) 4)
      rw [← funext (hPF p), trace_spatialHessianMatrix_const_mul hSmooth.contDiffAt,
        ← funext hA, hTrace, mul_zero]
    simp only [hOne, integral_zero]

set_option maxHeartbeats 4000000 in
/-- The independent real charge densities contract at fifth order only
through the source quartic and target dipole when the source mean
dipole, quadrupole and octupole vanish. -/
theorem chargeCrossSum_integral_independent_rankFourDipole
    {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [Fintype κ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (q : ι → ℝ) (r : κ → ℝ) (x : X → ι → Spatial) (y : Y → κ → Spatial)
    (f : X → ℝ) (g : Y → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    let D₁ (a : X) := chargeDipole q (x a)
    let D₂ (b : Y) := chargeDipole r (y b)
    let C₁ (a : X) := ∑ i, q i • coulombRankFourDipoleFactor e (x a i)
    let C₂ (b : Y) := ∑ j, r j • coulombRankFourDipoleFactor e (y b j)
    let Q₁ (a : X) := chargeQuadrupoleTensor q (x a)
    let Q₂ (b : Y) := chargeQuadrupoleTensor r (y b)
    let O₁ (a : X) := ∑ i, q i • coulombOctupoleSourceTensor e (x a i)
    let O₂ (b : Y) := ∑ j, r j • coulombOctupoleSourceTensor e (y b j)
    Integrable (fun a => f a • D₁ a) μ → Integrable (fun b => g b • D₂ b) ν →
    Integrable (fun a => f a • C₁ a) μ → Integrable (fun b => g b • C₂ b) ν →
    Integrable (fun a => f a • Q₁ a) μ → Integrable (fun b => g b • Q₂ b) ν →
    Integrable (fun a => f a • O₁ a) μ → Integrable (fun b => g b • O₂ b) ν →
    (∫ a, f a • D₁ a ∂μ) = 0 → (∫ a, f a • Q₁ a ∂μ) = 0 → (∫ a, f a • O₁ a ∂μ) = 0 →
    (∫ p : X × Y, chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 5) * (f p.1 * g p.2) ∂μ.prod ν) =
      ⟪∫ a, f a • C₁ a ∂μ, ∫ b, g b • D₂ b ∂ν⟫_ℝ := by
  intro D₁ D₂ C₁ C₂ Q₁ Q₂ O₁ O₂ hD₁ hD₂ hC₁ hC₂ hQ₁ hQ₂ hO₁ hO₂ hzD hzQ hzO
  let L : M →L[ℝ] M →L[ℝ] ℝ := mixedQuinticTraceBilinear
  have hCD := integral_mixedQuintic_bilinear (innerSL ℝ).flip C₁ D₂ f g hC₁ hD₂
  have hDC := integral_mixedQuintic_bilinear (innerSL ℝ) D₁ C₂ f g hD₁ hC₂
  have hOQ := integral_mixedQuintic_bilinear L O₁ Q₂ f g hO₁ hQ₂
  have hQO := integral_mixedQuintic_bilinear L.flip Q₁ O₂ f g hQ₁ hO₂
  have hKey (p : X × Y) : chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 5) =
        (((innerSL ℝ).flip (C₁ p.1) (D₂ p.2) - (innerSL ℝ) (D₁ p.1) (C₂ p.2)) +
          (L (O₁ p.1) (Q₂ p.2) - L.flip (Q₁ p.1) (O₂ p.2))) :=
    chargeCrossSum_quintic_neutral_moment_decomposition q r (x p.1) (y p.2) e he hq hr
  simp_rw [hKey, add_mul, sub_mul]
  let u (p : X × Y) := (innerSL ℝ).flip (C₁ p.1) (D₂ p.2) * (f p.1 * g p.2)
  let v (p : X × Y) := (innerSL ℝ) (D₁ p.1) (C₂ p.2) * (f p.1 * g p.2)
  let s (p : X × Y) := L (O₁ p.1) (Q₂ p.2) * (f p.1 * g p.2)
  let t (p : X × Y) := L.flip (Q₁ p.1) (O₂ p.2) * (f p.1 * g p.2)
  have hu : (∫ p, u p ∂μ.prod ν) = ⟪∫ a, f a • C₁ a ∂μ, ∫ b, g b • D₂ b ∂ν⟫_ℝ := calc
    _ = _ := hCD.2
    _ = _ := by
      change ⟪∫ b, g b • D₂ b ∂ν, ∫ a, f a • C₁ a ∂μ⟫_ℝ = _
      exact real_inner_comm _ _
  have hv : (∫ p, v p ∂μ.prod ν) = 0 := hDC.2.trans (by rw [hzD, map_zero]; rfl)
  have hs : (∫ p, s p ∂μ.prod ν) = 0 := hOQ.2.trans (by rw [hzO, map_zero]; rfl)
  have ht : (∫ p, t p ∂μ.prod ν) = 0 := hQO.2.trans (by rw [hzQ, map_zero]; rfl)
  calc
    _ = (∫ p, (u - v) p ∂μ.prod ν) + ∫ p, (s - t) p ∂μ.prod ν :=
      integral_add (hCD.1.sub hDC.1) (hOQ.1.sub hQO.1)
    _ = ((∫ p, u p ∂μ.prod ν) - ∫ p, v p ∂μ.prod ν) +
        ((∫ p, s p ∂μ.prod ν) - ∫ p, t p ∂μ.prod ν) :=
      congrArg₂ (· + ·) (integral_sub hCD.1 hDC.1) (integral_sub hOQ.1 hQO.1)
    _ = _ := by rw [hu, hv, hs, ht, sub_zero, sub_self, add_zero]

set_option maxHeartbeats 6500000 in
/-- The actual weighted body-frame inverse-sixth coefficient of independent
neutral quantum mixtures is the gradient of the mean exterior rank-four
source contracted with the mean target dipole. -/
theorem bodyFrameMultipoleMatrixCoefficient_mixedProduct_rankFourDipole
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons) :
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    let zw (ab : a × b) (ij : i × j) := z ab.1 ij.1 * w ab.2 ij.2
    let q := fragmentPointCharge m ν false (n := S.card)
    let r := fragmentPointCharge m ν true (n := n - S.card)
    let x := bodyFrameChargePosition m ν false Z₁ (k := S.card)
    let y := bodyFrameChargePosition m ν true Z₂ (k := n - S.card)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    let d₁ p := f p • chargeDipole q (x p)
    let d₂ p := g p • chargeDipole r (y p)
    let Q₁ p := f p • chargeQuadrupoleTensor q (x p)
    let Q₂ p := g p • chargeQuadrupoleTensor r (y p)
    let O₂ p := g p • (∑ l, r l • coulombOctupoleSourceTensor e (y p l))
    let K := bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d 5)
    (∀ (ab : a × b) (s : Spins n), Integrable (fun p => (K p : ℂ) *
      conj (bodyFrameProductSumValue S U V (zw ab) s p) * bodyFrameProductSumValue S U V (zw ab) s p)) →
    Integrable d₁ → Integrable d₂ → Integrable Q₁ → Integrable Q₂ → Integrable O₂ →
    Measurable f → Measurable g →
    (∀ l, Integrable (fun p => ‖f p‖ * ‖x p l‖ ^ 4)) →
    (∀ l, Integrable (fun p => ‖g p‖ * ‖y p l‖ ^ 4)) →
    (∀ k l l', Integrable (fun p => f p * (chargeOctupoleTensor q (x p)).slice k l l')) →
    (mixedSpatialSymmetricCubic volume f (fun p => chargeOctupoleTensor q (x p))).polynomial = 0 →
    (∫ p, d₁ p) = 0 → (∫ p, Q₁ p) = 0 →
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U V (zw ab) (zw ab) e 5).re) =
      ⟪∇ (exteriorHomogeneousPotential 4 (mixedChargeHexadecapolarPolynomial volume q x f)) e,
        ∫ p, d₂ p⟫_ℝ := by
  intro U V zw q r x y f g d₁ d₂ Q₁ Q₂ O₂ K hInt hd₁ hd₂ hQ₁ hQ₂ hO₂ hf hg hx4 hy4 hx3 hOct hz₁ hzQ
  have hP (ab : a × b) :=
    bodyFrameMultipoleMatrixCoefficient_product_re m ν Z₁ Z₂ S u v (z ab.1) (w ab.2) e 5 (hInt ab)
  have hq : ∑ l, q l = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ l, r l = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  have hXML (l : FragmentChargeIndex m ν false S.card) : Measurable (fun p => x p l) := by
    cases l with
    | inl l => exact measurable_const
    | inr l => exact (continuous_apply l).measurable
  have hYML (l : FragmentChargeIndex m ν true (n - S.card)) : Measurable (fun p => y p l) := by
    cases l with
    | inl l => exact measurable_const
    | inr l => exact (continuous_apply l).measurable
  obtain ⟨hC₁, hGrad⟩ := integral_chargeRankFourDipoleFactor_eq_exterior_gradient volume q x f hXML hf hx4 e he
  have hC₂ := (integral_chargeRankFourDipoleFactor_eq_exterior_gradient volume r y g hYML hg hy4 e he).1
  obtain ⟨hO₁, hMeanO₁⟩ := integral_chargeOctupoleSourceTensor_eq_halfHessian volume q x f e he hx3
  have hzO : (∫ p, f p • ∑ l, q l • coulombOctupoleSourceTensor e (x p l)) = 0 := by
    have hZero : exteriorHomogeneousPotential 3 (0 : Spatial → ℝ) = 0 := by
      funext x
      exact mul_zero _
    have hHess : spatialHessianMatrix (0 : Spatial → ℝ) e = 0 := by
      apply (spatialHessianMatrix_eq_zero_iff _ _).mpr
      simp
    rw [hMeanO₁, hOct, hZero, hHess, smul_zero]
  calc
    _ = ∑ ab : a × b, (α ab.1 * β ab.2) * ∫ p, K p *
        (fragmentCoefficientDensity u (z ab.1) p.1 * fragmentCoefficientDensity v (w ab.2) p.2) :=
      Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) (hP ab).2
    _ = ∫ p : Positions S.card × Positions (n - S.card), K p * (f p.1 * g p.2) :=
      (integral_independent_finite_mixture volume K
        (fun h => fragmentCoefficientDensity u (z h)) (fun h => fragmentCoefficientDensity v (w h))
        α β (fun h l => (hP (h, l)).1)).symm
    _ = _ := by
      rw [Measure.volume_eq_prod, ← hGrad]
      exact chargeCrossSum_integral_independent_rankFourDipole q r x y f g e he hq hr
        hd₁ hd₂ hC₁ hC₂ hQ₁ hQ₂ hO₁ hO₂ hz₁ hzQ hzO

end Isomerization
