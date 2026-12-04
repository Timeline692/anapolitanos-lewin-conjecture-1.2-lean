import Isomerization.CoulombOctupoleTrace
import Isomerization.ExteriorHarmonicJet
import Isomerization.ExteriorRadialHessian
import Isomerization.SpatialHessianMatrix

open Filter
open scoped BigOperators InnerProductSpace Matrix

noncomputable section
namespace Isomerization

/-- The interior harmonic cubic giving the third-order moment of a point charge. -/
def rankOneOctupolePolynomial (a x : Spatial) : ℝ :=
  (1 / 2 : ℝ) * (5 * ⟪a, x⟫_ℝ ^ 3 - 3 * ‖a‖ ^ 2 * (‖x‖ ^ 2 * ⟪a, x⟫_ℝ))

theorem contDiff_rankOneOctupolePolynomial (a : Spatial) :
    ContDiff ℝ 2 (rankOneOctupolePolynomial a) := by
  unfold rankOneOctupolePolynomial
  exact contDiff_const.mul ((contDiff_const.mul ((innerSL ℝ a).contDiff.pow 3)).sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).mul (innerSL ℝ a).contDiff)))

private theorem fderiv_rankOneOctupolePolynomial_apply (a x v : Spatial) :
    fderiv ℝ (rankOneOctupolePolynomial a) x v =
      ((15 * ⟪a, x⟫_ℝ ^ 2 - 3 * ‖a‖ ^ 2 * ‖x‖ ^ 2) * ⟪a, v⟫_ℝ -
        6 * ‖a‖ ^ 2 * ⟪a, x⟫_ℝ * ⟪x, v⟫_ℝ) / 2 := by
  have hLin : HasFDerivAt (fun z : Spatial => ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hNorm := (hasFDerivAt_id x).norm_sq
  have h := (((hLin.pow 3).const_mul (5 : ℝ)).sub
    ((hNorm.fun_mul hLin).const_mul (3 * ‖a‖ ^ 2))).const_mul (1 / 2 : ℝ)
  change HasFDerivAt (rankOneOctupolePolynomial a) _ x at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem fderiv_fderiv_rankOneOctupolePolynomial_apply (a x u v : Spatial) :
    fderiv ℝ (fderiv ℝ (rankOneOctupolePolynomial a)) x u v =
      15 * ⟪a, x⟫_ℝ * ⟪a, u⟫_ℝ * ⟪a, v⟫_ℝ - 3 * ‖a‖ ^ 2 *
        (⟪x, u⟫_ℝ * ⟪a, v⟫_ℝ + ⟪a, u⟫_ℝ * ⟪x, v⟫_ℝ + ⟪a, x⟫_ℝ * ⟪u, v⟫_ℝ) := by
  let P := rankOneOctupolePolynomial a
  have hp : DifferentiableAt ℝ (fderiv ℝ P) x :=
    ((contDiff_rankOneOctupolePolynomial a).contDiffAt.fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hEval := hp.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hLin : HasFDerivAt (fun z : Spatial => ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  have hSecond : HasFDerivAt (fun z : Spatial => ⟪v, z⟫_ℝ) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt
  have hNorm := (hasFDerivAt_id x).norm_sq
  have hTerm₁ :=
    (((hLin.pow 2).const_mul (15 : ℝ)).sub (hNorm.const_mul (3 * ‖a‖ ^ 2))).mul_const ⟪a, v⟫_ℝ
  have hTerm₂ := (hLin.fun_mul hSecond).const_mul (6 * ‖a‖ ^ 2)
  have hTarget := (hTerm₁.sub hTerm₂).const_mul (1 / 2 : ℝ)
  have hFun : (fun z => fderiv ℝ P z v) = fun z : Spatial =>
      (1 / 2 : ℝ) * ((15 * ⟪a, z⟫_ℝ ^ 2 - 3 * ‖a‖ ^ 2 * ‖z‖ ^ 2) * ⟪a, v⟫_ℝ -
        6 * ‖a‖ ^ 2 * (⟪a, z⟫_ℝ * ⟪v, z⟫_ℝ)) := by
    funext z
    rw [fderiv_rankOneOctupolePolynomial_apply, real_inner_comm z v]
    ring
  rw [hFun] at hEval
  have h := congrArg (fun L : Spatial →L[ℝ] ℝ => L u) (hEval.unique hTarget)
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul] at h
  rw [h, real_inner_comm v x, real_inner_comm v u]
  ring

/-- Half of the true exterior Coulomb octupole Hessian is the matrix
of the cubic source displacement paired with a quadratic target. -/
theorem coulombOctupoleSourceTensor_eq_halfHessian (e a : Spatial) (he : ‖e‖ = 1) :
    coulombOctupoleSourceTensor e a = (1 / 2 : ℝ) • spatialHessianMatrix
      (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial a)) e := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let R (y : Spatial) := ‖y‖ ^ (-7 : ℤ)
  let P := rankOneOctupolePolynomial a
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hR : ContDiffAt ℝ 2 R e := by
    have hRpow : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ((-7 : ℤ) : ℝ)) e :=
      (contDiffAt_norm ℝ he₀).rpow_const_of_ne (norm_ne_zero_iff.mpr he₀)
    simpa only [R, Real.rpow_intCast] using hRpow
  have hP : ContDiffAt ℝ 2 P e := (contDiff_rankOneOctupolePolynomial a).contDiffAt
  have hRVal : R e = 1 := by simp only [R, he, one_zpow]
  have hGrad (u : Spatial) : fderiv ℝ R e u = (-7 : ℝ) * ⟪e, u⟫_ℝ := by
    change fderiv ℝ (fun y : Spatial => ‖y‖ ^ (-7 : ℤ)) e u = _
    rw [fderiv_norm_zpow_unit (-7) he]
    simp
  have hRad (u v : Spatial) :
      fderiv ℝ (fderiv ℝ R) e u v = 63 * ⟪e, u⟫_ℝ * ⟪e, v⟫_ℝ - 7 * ⟪u, v⟫_ℝ := by
    change fderiv ℝ (fderiv ℝ (fun y : Spatial => ‖y‖ ^ (-7 : ℤ))) e u v = _
    refine (fderiv_fderiv_norm_zpow_unit_apply (-7) he u v).trans ?_
    norm_num
    ring
  ext i j
  have hOrth : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  change coulombOctupoleSourceTensor e a i j =
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y => R y * P y)) e (b i) (b j)
  rw [fderiv_fderiv_mul_apply_of_contDiffAt hR hP, hRVal, hGrad, hGrad, hRad]
  have hCoords (x : Spatial) (k : Fin 3) : WithLp.ofLp x k = x k := rfl
  simp only [coulombOctupoleSourceTensor, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, spatialOuter, Matrix.vecMulVec_apply, P,
    fderiv_rankOneOctupolePolynomial_apply, fderiv_fderiv_rankOneOctupolePolynomial_apply,
    rankOneOctupolePolynomial, hOrth, b, EuclideanSpace.inner_basisFun_real,
    real_inner_comm a e, he, one_pow, mul_one, one_mul, hCoords]
  ring

/-- The interior cubic of a finite charge list. -/
def chargeOctupolarPolynomial {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (z : Spatial) : ℝ :=
  ∑ i, q i * rankOneOctupolePolynomial (x i) z

private theorem spatialHessianMatrix_exteriorChargeOctupole_eq_sum
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) (e : Spatial) (he : e ≠ 0) :
    spatialHessianMatrix (exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x)) e =
      ∑ i, q i • spatialHessianMatrix
        (exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (x i))) e := by
  let F (i : ι) := exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (x i))
  have hF (i : ι) (y : Spatial) (hy : y ≠ 0) : ContDiffAt ℝ 2 (F i) y := by
    have hr : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ ((-7 : ℤ) : ℝ)) y :=
      (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
    have hr' : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ (-7 : ℤ)) y := by
      simpa only [Real.rpow_intCast] using hr
    exact hr'.mul (contDiff_rankOneOctupolePolynomial (x i)).contDiffAt
  have hDef : exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x) =
      fun y => ∑ i, q i * F i y := by
    funext y
    simp only [F, exteriorHomogeneousPotential, chargeOctupolarPolynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hNear : (fderiv ℝ (fun y => ∑ i, q i * F i y)) =ᶠ[nhds e]
      (fun y => ∑ i, q i • fderiv ℝ (F i) y) := by
    filter_upwards [IsOpen.eventually_mem isOpen_ne he] with y hy
    rw [fderiv_fun_sum (fun i _ => ((hF i y hy).differentiableAt (by norm_num)).const_mul (q i))]
    apply Finset.sum_congr rfl
    intro i _
    exact (((hF i y hy).differentiableAt (by norm_num)).hasFDerivAt.const_mul (q i)).fderiv
  have hF' (i : ι) : DifferentiableAt ℝ (fderiv ℝ (F i)) e :=
    ((hF i e he).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hDeriv : fderiv ℝ (fun y => ∑ i, q i • fderiv ℝ (F i) y) e =
      ∑ i, q i • fderiv ℝ (fderiv ℝ (F i)) e := by
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun i y => q i • fderiv ℝ (F i) y)
      (fun i _ => (hF' i).const_smul (q i))]
    apply Finset.sum_congr rfl
    intro i _
    exact ((hF' i).hasFDerivAt.const_smul (q i)).fderiv
  ext i j
  change fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x))) e
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
  rw [hDef, hNear.fderiv_eq, hDeriv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, spatialHessianMatrix, F]

/-- The neutral zero-dipole inverse-sixth coefficient with zero source
quadrupole is the trace pairing of half the actual source exterior cubic
Hessian with the target's traceless quadrupole. -/
theorem chargeCrossSum_quintic_eq_exteriorOctupoleHessian_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hQuad : chargeQuadrupoleTensor q x = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 5) =
      Matrix.trace (((1 / 2 : ℝ) • spatialHessianMatrix
        (exteriorHomogeneousPotential 3 (chargeOctupolarPolynomial q x)) e) *
          chargeQuadrupoleTensor r y) := by
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  rw [chargeCrossSum_quintic_eq_octupoleSource_trace q r x y e he hq hr hx hy hQuad,
    spatialHessianMatrix_exteriorChargeOctupole_eq_sum q x e he₀, Finset.smul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coulombOctupoleSourceTensor_eq_halfHessian e (x i) he, smul_comm (q i) (1 / 2 : ℝ)]

end Isomerization
