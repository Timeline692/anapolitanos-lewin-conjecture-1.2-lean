import Isomerization.FragmentTranslationClosedKinetic
import Isomerization.FragmentTranslationMetricVariation

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "End" => Spatial →L[ℝ] Spatial
local notation "axis" => EuclideanSpace.single (𝕜 := ℝ) (ι := Fin 3)

private def directionReal (Z : Fin 3 → ℂ) : Spatial := WithLp.toLp 2 fun k => (Z k).re
private def directionImag (Z : Fin 3 → ℂ) : Spatial := WithLp.toLp 2 fun k => (Z k).im

private theorem sum_coord_smul_axis (v : Spatial) : ∑ k : Fin 3, v k • axis k 1 = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v

private theorem direction_inner_coords (v w : Spatial) :
    ⟪v, w⟫_ℝ = ∑ k : Fin 3, v k * w k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Evaluation of all transported axes gives the quadratic form of the
reference kinetic metric on the real and imaginary parts of the complex jet. -/
theorem sum_sq_transport_axes_eq_metric (Q : End) (Z : Fin 3 → ℂ) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (Q (axis j 1)) k • Z k‖ ^ 2) =
      ⟪(Q * Q.adjoint) (directionReal Z), directionReal Z⟫_ℝ +
      ⟪(Q * Q.adjoint) (directionImag Z), directionImag Z⟫_ℝ := by
  have hParseval (w : Spatial) :
      (∑ j : Fin 3, ⟪Q (axis j 1), w⟫_ℝ ^ 2) = ⟪(Q * Q.adjoint) w, w⟫_ℝ := by
    change (∑ j : Fin 3, ⟪Q (axis j 1), w⟫_ℝ ^ 2) = ⟪Q (Q.adjoint w), w⟫_ℝ
    simp_rw [← ContinuousLinearMap.adjoint_inner_right Q]
    rw [real_inner_self_eq_norm_sq]
    simpa only [EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_right (Q.adjoint w)
  rw [← hParseval, ← hParseval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    direction_inner_coords, direction_inner_coords]
  simp only [directionReal, directionImag, PiLp.toLp_apply, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, pow_two]

/-- Reference weak gradient with the half-log-Jacobian correction. -/
def fragmentTranslationReferenceJet (r : ℝ) (c y : ι → Spatial) (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (x : Positions n) (k : Fin 3) : ℂ :=
  u.val (s, some (i, k)) x -
    ((1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z))
      (x i) (axis k 1)) • u.val (s, none) x

/-- The closed kinetic energy density in fixed reference coordinates. -/
def fragmentTranslationClosedMetricDensity (r : ℝ) (c y : ι → Spatial)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n) : ℝ :=
  let Z := fragmentTranslationReferenceJet r c y u s i x
  let M := fragmentTranslationKineticMetric r c y (x i)
  ⟪M (directionReal Z), directionReal Z⟫_ℝ + ⟪M (directionImag Z), directionImag Z⟫_ℝ

theorem fragmentTranslationClosedMetricDensity_ae (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : End) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) :
    (fun x => ∑ j : Fin 3, ‖fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u x‖ ^ 2)
      =ᵐ[volume] fragmentTranslationClosedMetricDensity r c y u s i := by
  have hComponents := ae_all_iff.mpr fun j : Fin 3 =>
    fragmentTranslationClosedDerivative_ae r c y H hSmooth hLip hJ hB u s i j
  filter_upwards [hComponents] with x hx
  let Q : End := (A (x i)).symm
  have hTransport (j : Fin 3) : fragmentTranslationInverseAxis H (x i) j = Q (axis j 1) :=
    congrArg (fun T : End => T (axis j 1))
      (inverse_fragmentTranslationDifferential_eq r c y H hMap hSmooth A hA (x i)).symm
  rw [fragmentTranslationClosedMetricDensity, fragmentTranslationKineticMetric_eq_inverse_adjoint
    r c y (x i) (A (x i)) (hA (x i)), ← sum_sq_transport_axes_eq_metric]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [hx j, fragmentTranslationLogCoefficient, hTransport]
  let L := fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) (x i)
  let v := Q (axis j 1)
  have hL : L v = ∑ k : Fin 3, v k * L (axis k 1) := by
    conv_lhs => rw [← sum_coord_smul_axis v]
    simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ k : Fin 3, v k • u.val (s, some (i, k)) x) -
      ((1 / 2 : ℝ) * L v) • u.val (s, none) x =
    ∑ k : Fin 3, v k • (u.val (s, some (i, k)) x -
      ((1 / 2 : ℝ) * L (axis k 1)) • u.val (s, none) x)
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  rw [← Finset.sum_smul, hL, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem integrable_fragmentTranslationClosedMetricDensity (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : End) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) :
    Integrable (fragmentTranslationClosedMetricDensity r c y u s i) := by
  exact (integrable_finset_sum Finset.univ fun j _ =>
    spinorL2_integrable_norm_sq (fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u)).congr
      (fragmentTranslationClosedMetricDensity_ae r c y H hMap hSmooth hLip hJ hB A hA u s i)

/-- The exact fixed-reference kinetic energy of the closed state. -/
theorem closedKinetic_fragmentTranslation_eq_integral_metric (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : End) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (U : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n)
    (hCore : ∀ ψ, U (formCoreToClosure n ψ) =
      formCoreToClosure n (fragmentTranslationFormCore r c y H hMap hJ ψ))
    (u : sobolevGraphClosure n) :
    ‖u‖ ^ 2 - closedMass u = ∑ s : Spins n, ∑ i : Fin n,
      ∫ x, fragmentTranslationClosedMetricDensity r c y (U u) s i x := by
  rw [closedKinetic_fragmentTranslation_pullback r c y H hMap hSmooth hLip hJ hB A hA U hCore]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [spinorL2_norm_sq_eq_integral]
  rw [← integral_finset_sum Finset.univ (fun j _ =>
    spinorL2_integrable_norm_sq (fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j (U u)))]
  exact integral_congr_ae (fragmentTranslationClosedMetricDensity_ae r c y H hMap hSmooth
    hLip hJ hB A hA (U u) s i)

end Isomerization
