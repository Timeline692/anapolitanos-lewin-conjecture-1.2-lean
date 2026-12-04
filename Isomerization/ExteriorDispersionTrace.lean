import Isomerization.SpatialHessianMatrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Spatial → E →L[ℝ] F} {x : Spatial}
    (hA : DifferentiableAt ℝ A x) (u : Spatial) (v : E) :
    fderiv ℝ (fun y => A y v) x u = fderiv ℝ A x u v := by
  rw [(hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]

private theorem hessian_normSq_apply (Z : Spatial → H)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : Spatial} (hx : x ≠ 0) (u v : Spatial) :
    fderiv ℝ (fderiv ℝ (fun y => ‖Z y‖ ^ 2)) x u v =
      2 * (⟪Z x, fderiv ℝ (fderiv ℝ Z) x u v⟫_ℝ + ⟪fderiv ℝ Z x u, fderiv ℝ Z x v⟫_ℝ) := by
  have hAt (y : Spatial) (hy : y ≠ 0) : ContDiffAt ℝ 2 Z y :=
    hZ.contDiffAt (isOpen_ne.mem_nhds hy)
  have hD (y : Spatial) (hy : y ≠ 0) : DifferentiableAt ℝ Z y :=
    (hAt y hy).differentiableAt (by norm_num)
  let F (y : Spatial) := ‖Z y‖ ^ 2
  let A := fderiv ℝ Z
  have hA : DifferentiableAt ℝ A x :=
    ((hAt x hx).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hF : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (((hAt x hx).norm_sq ℝ).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hAv : DifferentiableAt ℝ (fun y => A y v) x := hA.clm_apply (differentiableAt_const v)
  have hEq : (fun y => fderiv ℝ F y v) =ᶠ[𝓝 x] fun y => 2 * ⟪Z y, A y v⟫_ℝ := by
    filter_upwards [isOpen_ne.eventually_mem hx] with y hy
    change fderiv ℝ (fun z => ‖Z z‖ ^ 2) y v = _
    rw [((hD y hy).hasFDerivAt.norm_sq).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, nsmul_eq_mul,
      Nat.cast_ofNat, innerSL_apply, A]
  change fderiv ℝ (fderiv ℝ F) x u v = _
  rw [← fderiv_apply_const hF u v, hEq.fderiv_eq,
    fderiv_const_mul ((hD x hx).inner ℝ hAv), ContinuousLinearMap.smul_apply, smul_eq_mul,
    fderiv_inner_apply ℝ (hD x hx) hAv, fderiv_apply_const hA u v]

/-- The Laplacian of the squared norm of a Hilbert-valued harmonic field
is twice the sum of the squared norms of its coordinate derivatives. -/
theorem trace_spatialHessianMatrix_normSq_of_harmonic (Z : Spatial → H)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : Spatial} (hx : x ≠ 0)
    (hH : ∑ i, fderiv ℝ (fderiv ℝ Z) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0) :
    (spatialHessianMatrix (fun y => ‖Z y‖ ^ 2) x).trace =
      2 * ∑ i, ‖fderiv ℝ Z x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, spatialHessianMatrix, hessian_normSq_apply Z hZ hx,
    real_inner_self_eq_norm_sq]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← inner_sum, hH, inner_zero_right, zero_add]

private theorem normSq_continuousLinearMap_apply_le (L : Spatial →L[ℝ] H) (x : Spatial) :
    ‖L x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖L (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hx : ∑ i, x i • b i = x := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  have hL : L x = ∑ i, x i • L (b i) := by
    simpa only [map_sum, map_smul] using congrArg (fun y : Spatial => L y) hx.symm
  have hTriangle : ‖L x‖ ≤ ∑ i, |x i| * ‖L (b i)‖ := by
    rw [hL]
    simpa only [norm_smul, Real.norm_eq_abs] using (norm_sum_le Finset.univ fun i => x i • L (b i))
  have hSumNonneg : 0 ≤ ∑ i, |x i| * ‖L (b i)‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  calc
    _ ≤ (∑ i, |x i| * ‖L (b i)‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hSumNonneg).mpr hTriangle
    _ ≤ (∑ i, |x i| ^ 2) * ∑ i, ‖L (b i)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun i => ‖L (b i)‖)
    _ = _ := by simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, b]

/-- A Hilbert-valued harmonic field satisfying the degree `-3` radial
Euler equation has the dispersion trace lower bound in the punctured exterior. -/
theorem trace_spatialHessianMatrix_dispersion_ge (Z : Spatial → H)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : Spatial} (hx : x ≠ 0)
    (hH : ∑ i, fderiv ℝ (fderiv ℝ Z) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hEuler : fderiv ℝ Z x x = (-3 : ℝ) • Z x) :
    18 * ‖Z x‖ ^ 2 / ‖x‖ ^ 2 ≤ (spatialHessianMatrix (fun y => ‖Z y‖ ^ 2) x).trace := by
  rw [trace_spatialHessianMatrix_normSq_of_harmonic Z hZ hx hH]
  have h := normSq_continuousLinearMap_apply_le (fderiv ℝ Z x) x
  rw [hEuler, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow] at h
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _)).mpr
  nlinarith only [h]

end Isomerization
