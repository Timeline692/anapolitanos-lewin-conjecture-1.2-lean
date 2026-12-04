import Isomerization.SpatialHessianMatrix
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv

open MvPolynomial

noncomputable section
namespace Isomerization

private def spatialEval (p : MvPolynomial (Fin 3) ℝ) (x : Spatial) : ℝ :=
  p.eval (fun j => x j)

private theorem spatialEval_C (a : ℝ) : spatialEval (C a) = fun _ => a := by
  ext x
  simp [spatialEval]

private theorem spatialEval_add (p q : MvPolynomial (Fin 3) ℝ) :
    spatialEval (p + q) = fun x => spatialEval p x + spatialEval q x := by
  ext x
  simp [spatialEval]

private theorem spatialEval_mul_X (p : MvPolynomial (Fin 3) ℝ) (j : Fin 3) :
    spatialEval (p * X j) = fun x => spatialEval p x * x j := by
  ext x
  simp [spatialEval]

private theorem contDiff_spatialEval (p : MvPolynomial (Fin 3) ℝ) :
    ContDiff ℝ 2 (spatialEval p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [spatialEval_C]; exact contDiff_const
  | add p q hp hq => rw [spatialEval_add]; exact hp.add hq
  | mul_X p j hp =>
    rw [spatialEval_mul_X]
    let proj : Spatial →L[ℝ] ℝ := EuclideanSpace.proj j
    exact hp.mul proj.contDiff

private theorem fderiv_spatialEval_basis (p : MvPolynomial (Fin 3) ℝ) (x : Spatial) (i : Fin 3) :
    fderiv ℝ (spatialEval p) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = spatialEval (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spatialEval_C, spatialEval]
  | add p q hp hq =>
    have hpDiff := (contDiff_spatialEval p).differentiable (by norm_num) x
    have hqDiff := (contDiff_spatialEval q).differentiable (by norm_num) x
    rw [spatialEval_add, fderiv_fun_add hpDiff hqDiff]
    simp only [ContinuousLinearMap.add_apply, hp, hq, map_add, spatialEval_add]
  | mul_X p j hp =>
    have hpDiff := (contDiff_spatialEval p).differentiable (by norm_num) x
    let proj : Spatial →L[ℝ] ℝ := EuclideanSpace.proj j
    rw [spatialEval_mul_X]
    change fderiv ℝ (fun y => spatialEval p y * proj y) x _ = _
    rw [fderiv_fun_mul hpDiff proj.differentiableAt, proj.fderiv]
    rw [pderiv_mul, spatialEval_add]
    have hBasis : proj (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        spatialEval (pderiv i (X j)) x := by
      simp [proj, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply,
        Pi.single_apply, spatialEval, apply_ite]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hBasis, hp]
    simp only [spatialEval, map_mul, eval_X, proj, PiLp.proj_apply]
    ring

/-- The formal Laplacian of a real spatial polynomial evaluates to the trace of
its spatial Hessian. -/
theorem eval_spatialPolynomialLaplacian_eq_trace (p : MvPolynomial (Fin 3) ℝ) (x : Spatial) :
    (∑ i : Fin 3, pderiv i (pderiv i p)).eval (fun j => x j) =
      (spatialHessianMatrix (fun y : Spatial => p.eval (fun j => y j)) x).trace := by
  rw [Matrix.trace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let b := EuclideanSpace.basisFun (Fin 3) ℝ i
  have hFirst : (fun y => fderiv ℝ (spatialEval p) y b) = spatialEval (pderiv i p) :=
    funext fun y => fderiv_spatialEval_basis p y i
  have hDiff := ((contDiff_spatialEval p).fderiv_right (m := 1) (by norm_num)).differentiable_one x
  have hSecond := fderiv_clm_apply hDiff (differentiableAt_const b)
  have hApply := congrArg (fun L : Spatial →L[ℝ] ℝ => L b) hSecond
  rw [hFirst] at hApply
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] at hApply
  change spatialEval (pderiv i (pderiv i p)) x = fderiv ℝ (fderiv ℝ (spatialEval p)) x b b
  rw [← hApply]
  exact (fderiv_spatialEval_basis (pderiv i p) x i).symm

/-- A real spatial polynomial with vanishing Hessian trace has zero formal
Laplacian after extension of scalars to the complex numbers. -/
theorem complexSpatialPolynomialLaplacian_eq_zero_of_trace
    (p : MvPolynomial (Fin 3) ℝ)
    (hp : ∀ x : Spatial, (spatialHessianMatrix (fun y : Spatial => p.eval (fun j => y j)) x).trace = 0) :
    ∑ i : Fin 3, pderiv i (pderiv i (p.map Complex.ofRealHom)) = 0 := by
  have hReal : ∑ i : Fin 3, pderiv i (pderiv i p) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    exact (eval_spatialPolynomialLaplacian_eq_trace p (WithLp.toLp 2 v)).trans (hp _)
  simp_rw [pderiv_map, ← map_sum, hReal, map_zero]

end Isomerization
