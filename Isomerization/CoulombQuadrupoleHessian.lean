import Isomerization.CoulombQuadrupoleTrace
import Isomerization.QuadrupoleInteriorJet
import Isomerization.ExteriorRadialHessian
import Isomerization.ExteriorHarmonicJet
import Isomerization.SpatialHessianMatrix

open Filter
open scoped Matrix BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The rank-one source tensor of the fourth homogeneous coefficient is
half the true exterior quadrupole Hessian at the unit separation vector. -/
theorem coulombQuadrupoleSourceTensor_eq_halfHessian (e a : Spatial) (he : ‖e‖ = 1) :
    coulombQuadrupoleSourceTensor e a = (1 / 2 : ℝ) • spatialHessianMatrix
      (exteriorHomogeneousPotential 2 (rankOneQuadrupolePolynomial a)) e := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let R (y : Spatial) := ‖y‖ ^ (-5 : ℤ)
  let P := rankOneQuadrupolePolynomial a
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hR : ContDiffAt ℝ 2 R e := by
    have hRpow : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ((-5 : ℤ) : ℝ)) e :=
      (contDiffAt_norm ℝ he₀).rpow_const_of_ne (norm_ne_zero_iff.mpr he₀)
    simpa only [R, Real.rpow_intCast] using hRpow
  have hP : ContDiffAt ℝ 2 P e := (contDiff_rankOneQuadrupolePolynomial a).contDiffAt
  have hRVal : R e = 1 := by simp only [R, he, one_zpow]
  have hGrad (u : Spatial) : fderiv ℝ R e u = (-5 : ℝ) * ⟪e, u⟫_ℝ := by
    change fderiv ℝ (fun y : Spatial => ‖y‖ ^ (-5 : ℤ)) e u = _
    rw [fderiv_norm_zpow_unit (-5) he]
    simp
  have hRad (u v : Spatial) :
      fderiv ℝ (fderiv ℝ R) e u v = 35 * ⟪e, u⟫_ℝ * ⟪e, v⟫_ℝ - 5 * ⟪u, v⟫_ℝ := by
    change fderiv ℝ (fderiv ℝ (fun y : Spatial => ‖y‖ ^ (-5 : ℤ))) e u v = _
    refine (fderiv_fderiv_norm_zpow_unit_apply (-5) he u v).trans ?_
    norm_num
    ring
  ext i j
  have hOrth : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    (orthonormal_iff_ite.mp b.orthonormal) i j
  change coulombQuadrupoleSourceTensor e a i j =
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (fun y => R y * P y)) e (b i) (b j)
  rw [fderiv_fderiv_mul_apply_of_contDiffAt hR hP, hRVal, hGrad, hGrad, hRad]
  have hCoords (x : Spatial) (k : Fin 3) : WithLp.ofLp x k = x k := rfl
  simp only [coulombQuadrupoleSourceTensor, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, spatialOuter, Matrix.vecMulVec_apply, P,
    fderiv_rankOneQuadrupolePolynomial_apply, fderiv_fderiv_rankOneQuadrupolePolynomial_apply,
    rankOneQuadrupolePolynomial, hOrth, b, EuclideanSpace.inner_basisFun_real,
    real_inner_comm a e, he, one_pow, one_mul, hCoords]
  ring

/-- For neutral finite charge groups with vanishing dipoles, the exact
degree-four interaction pairs the source exterior Hessians and the
target's traceless quadrupole. -/
theorem chargeCrossSum_quartic_eq_exteriorQuadrupoleHessian_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 4) =
      Matrix.trace ((∑ i, (q i / 2) • spatialHessianMatrix
        (exteriorHomogeneousPotential 2 (rankOneQuadrupolePolynomial (x i))) e) *
          chargeQuadrupoleTensor r y) := by
  rw [chargeCrossSum_quartic_of_neutral_of_zero_dipoles q r x y e hq hr hx hy,
    chargeCrossSum_quadrupolePairKernel_eq_trace q r x y e he]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coulombQuadrupoleSourceTensor_eq_halfHessian e (x i) he, smul_smul]
  congr 1
  ring

/-- The homogeneous interior polynomial of a finite source quadrupole. -/
def chargeQuadrupolarPolynomial {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (z : Spatial) : ℝ :=
  ∑ i, q i * rankOneQuadrupolePolynomial (x i) z

private theorem spatialHessianMatrix_exteriorCharge_eq_sum
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) (e : Spatial) (he : e ≠ 0) :
    spatialHessianMatrix (exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x)) e =
      ∑ i, q i • spatialHessianMatrix
        (exteriorHomogeneousPotential 2 (rankOneQuadrupolePolynomial (x i))) e := by
  let F (i : ι) := exteriorHomogeneousPotential 2 (rankOneQuadrupolePolynomial (x i))
  have hF (i : ι) (y : Spatial) (hy : y ≠ 0) : ContDiffAt ℝ 2 (F i) y := by
    have hr : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ ((-5 : ℤ) : ℝ)) y :=
      (contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)
    have hr' : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ (-5 : ℤ)) y := by
      simpa only [Real.rpow_intCast] using hr
    exact hr'.mul (contDiff_rankOneQuadrupolePolynomial (x i)).contDiffAt
  have hDef : exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x) =
      fun y => ∑ i, q i * F i y := by
    funext y
    simp only [F, exteriorHomogeneousPotential, chargeQuadrupolarPolynomial, Finset.mul_sum]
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
  change fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x))) e
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _
  rw [hDef, hNear.fderiv_eq, hDeriv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, spatialHessianMatrix, F]

/-- The complete signed Coulomb coefficient of order five, in the neutral
zero-dipole case, is the pairing of half the exterior source Hessian with
the target's traceless quadrupole. -/
theorem chargeCrossSum_quartic_eq_exteriorSourceHessian_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 4) =
      Matrix.trace (((1 / 2 : ℝ) • spatialHessianMatrix
        (exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x)) e) *
          chargeQuadrupoleTensor r y) := by
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  rw [chargeCrossSum_quartic_eq_exteriorQuadrupoleHessian_trace q r x y e he hq hr hx hy,
    spatialHessianMatrix_exteriorCharge_eq_sum q x e he₀, Finset.smul_sum]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  ring

end Isomerization
