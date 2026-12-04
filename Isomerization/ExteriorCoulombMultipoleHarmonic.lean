import Isomerization.CapCoulombNullFactor
import Isomerization.ExteriorBufferedTrialTrace
import Mathlib.Analysis.Calculus.FDeriv.Pow

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

private def axial (w x : Spatial) : ℝ := ⟪w, x⟫_ℝ

private def radialQuadratic (w x : Spatial) : ℝ := ‖w‖ ^ 2 * ‖x‖ ^ 2

/-- The real homogeneous extension of the physical direction coefficient. -/
def coulombDirectionReal (w : Spatial) (k : Fin 6) (x : Spatial) : ℝ :=
  let A := axial w x
  let B := radialQuadratic w x
  ![1, (-1 : ℝ) * A, (3 / 2) * A ^ 2 + (-1 / 2) * B,
    (-5 / 2) * A ^ 3 + (3 / 2) * (A * B),
    (35 / 8) * A ^ 4 + (-30 / 8) * (A ^ 2 * B) + (3 / 8) * B ^ 2,
    (-63 / 8) * A ^ 5 + (70 / 8) * (A ^ 3 * B) + (-15 / 8) * (A * B ^ 2)] k

theorem coulombDirectionReal_of_unit (w e : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    coulombDirectionReal w k e = coulombMultipoleCoeff e w k := by
  fin_cases k <;>
    simp [coulombDirectionReal, coulombMultipoleCoeff, coulombHomogeneousCoeff, axial, radialQuadratic,
      real_inner_comm w e, he] <;> ring

theorem coulombDirectionReal_smul (w x : Spatial) (k : Fin 6) (t : ℝ) :
    coulombDirectionReal w k (t • x) = t ^ k.val * coulombDirectionReal w k x := by
  have hA : axial w (t • x) = t * axial w x := real_inner_smul_right _ _ _
  have hB : radialQuadratic w (t • x) = t ^ 2 * radialQuadratic w x := by
    simp only [radialQuadratic, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  fin_cases k <;> simp [coulombDirectionReal, hA, hB] <;> ring

/-- The real direction polynomial agrees with the existing complex
homogeneous polynomial on all real vectors, with no normalization. -/
theorem eval_coulombDirectionPolynomial_eq_real (w x : Spatial) (k : Fin 6) :
    (coulombDirectionPolynomial w k).eval (fun i => (x i : ℂ)) = (coulombDirectionReal w k x : ℂ) := by
  let A : MvPolynomial (Fin 3) ℂ := ∑ i, MvPolynomial.X i * MvPolynomial.C (w i : ℂ)
  let B : MvPolynomial (Fin 3) ℂ := MvPolynomial.C ((‖w‖ ^ 2 : ℝ) : ℂ) * ∑ i : Fin 3, MvPolynomial.X i ^ 2
  have hDef : coulombDirectionPolynomial w k =
      ![1, -A, MvPolynomial.C (3 / 2) * A ^ 2 + MvPolynomial.C (-1 / 2) * B,
        MvPolynomial.C (-5 / 2) * A ^ 3 + MvPolynomial.C (3 / 2) * (A * B),
        MvPolynomial.C (35 / 8) * A ^ 4 + MvPolynomial.C (-30 / 8) * (A ^ 2 * B) + MvPolynomial.C (3 / 8) * B ^ 2,
        MvPolynomial.C (-63 / 8) * A ^ 5 + MvPolynomial.C (70 / 8) * (A ^ 3 * B) +
          MvPolynomial.C (-15 / 8) * (A * B ^ 2)] k := rfl
  have hA : A.eval (fun i => (x i : ℂ)) = (axial w x : ℂ) := by
    simp only [A, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    have h : (∑ i, x i * w i) = axial w x := by
      rw [axial, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      rfl
    exact_mod_cast h
  have hB : B.eval (fun i => (x i : ℂ)) = (radialQuadratic w x : ℂ) := by
    simp only [B, map_mul, map_sum, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have h : (∑ i : Fin 3, (x i : ℂ) ^ 2) = (‖x‖ ^ 2 : ℝ) := by
      exact_mod_cast (by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] :
        (∑ i : Fin 3, x i ^ 2) = ‖x‖ ^ 2)
    rw [h, radialQuadratic, Complex.ofReal_mul]
  rw [hDef]
  fin_cases k <;> simp [coulombDirectionReal, hA, hB, MvPolynomial.eval_C]

private theorem contDiff_axial (w : Spatial) : ContDiff ℝ 2 (axial w) := (innerSL ℝ w).contDiff

private theorem contDiff_radialQuadratic (w : Spatial) : ContDiff ℝ 2 (radialQuadratic w) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

theorem contDiff_coulombDirectionReal (w : Spatial) (k : Fin 6) : ContDiff ℝ 2 (coulombDirectionReal w k) := by
  have hA := contDiff_axial w
  have hB := contDiff_radialQuadratic w
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const.mul hA
  · exact (contDiff_const.mul (hA.pow 2)).add (contDiff_const.mul hB)
  · exact (contDiff_const.mul (hA.pow 3)).add (contDiff_const.mul (hA.mul hB))
  · exact ((contDiff_const.mul (hA.pow 4)).add (contDiff_const.mul ((hA.pow 2).mul hB))).add
      (contDiff_const.mul (hB.pow 2))
  · exact ((contDiff_const.mul (hA.pow 5)).add (contDiff_const.mul ((hA.pow 3).mul hB))).add
      (contDiff_const.mul (hA.mul (hB.pow 2)))

private theorem second_fderiv_pow_apply {f : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (m : ℕ) (u v : Spatial) :
    fderiv ℝ (fderiv ℝ (fun y => f y ^ m)) x u v =
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * f x ^ (m - 2)) * (fderiv ℝ f x u * fderiv ℝ f x v) +
        ((m : ℝ) * f x ^ (m - 1)) * fderiv ℝ (fderiv ℝ f) x u v := by
  let c (y : Spatial) := (m : ℝ) * f y ^ (m - 1)
  have hNear : fderiv ℝ (fun y => f y ^ m) =ᶠ[𝓝 x] fun y => c y • fderiv ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => by
      simpa only [c, nsmul_eq_mul] using fderiv_fun_pow m (hy.differentiableAt (by norm_num))
  have h₁ := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := ((hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hc := (h₁.pow (m - 1)).const_mul (m : ℝ)
  have h := ((hc.fun_smul h₂).congr_of_eventuallyEq hNear).fderiv
  rw [h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, nsmul_eq_mul, Nat.sub_sub, Nat.reduceAdd, smul_eq_mul]
  ring

private theorem trace_hessian_pow {f : Spatial → ℝ} {x : Spatial} (hf : ContDiffAt ℝ 2 f x) (m : ℕ) :
    (spatialHessianMatrix (fun y => f y ^ m) x).trace =
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * f x ^ (m - 2)) *
          (∑ i, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i) ^ 2) +
        ((m : ℝ) * f x ^ (m - 1)) * (spatialHessianMatrix f x).trace := by
  simp only [spatialHessianMatrix, Matrix.trace, Matrix.diag, second_fderiv_pow_apply hf,
    ← pow_two, Finset.sum_add_distrib, Finset.mul_sum]

private theorem trace_hessian_mul {f g : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (spatialHessianMatrix (fun y => f y * g y) x).trace =
      f x * (spatialHessianMatrix g x).trace + g x * (spatialHessianMatrix f x).trace +
        2 * ∑ i, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  simp only [spatialHessianMatrix, Matrix.trace, Matrix.diag, fderiv_fderiv_mul_apply_of_contDiffAt hf hg,
    Finset.sum_add_distrib]
  rw [show (∑ i : Fin 3, fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)) =
        ∑ i : Fin 3, fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i) *
          fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ i) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  simp only [← Finset.mul_sum]
  ring

private theorem fderiv_axial (w x v : Spatial) : fderiv ℝ (axial w) x v = ⟪w, v⟫_ℝ := by
  exact congrArg (fun L : Spatial →L[ℝ] ℝ => L v) ((innerSL ℝ w).fderiv (x := x))

private theorem trace_hessian_axial (w x : Spatial) : (spatialHessianMatrix (axial w) x).trace = 0 := by
  have h : fderiv ℝ (axial w) = fun _ => innerSL ℝ w := funext fun _ => (innerSL ℝ w).fderiv
  simp [spatialHessianMatrix, Matrix.trace, Matrix.diag, h]

private theorem fderiv_radialQuadratic (w x v : Spatial) :
    fderiv ℝ (radialQuadratic w) x v = (2 * ‖w‖ ^ 2) * ⟪x, v⟫_ℝ := by
  change fderiv ℝ (fun y : Spatial => ‖w‖ ^ 2 * ‖y‖ ^ 2) x v = _
  rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (‖w‖ ^ 2)).fderiv]
  simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply, smul_eq_mul]
  ring

private theorem trace_hessian_radialQuadratic (w x : Spatial) :
    (spatialHessianMatrix (radialQuadratic w) x).trace = 6 * ‖w‖ ^ 2 := by
  have h : fderiv ℝ (radialQuadratic w) = fun x => (2 * ‖w‖ ^ 2) • innerSL ℝ x := by
    funext x
    ext v
    exact fderiv_radialQuadratic w x v
  have h₂ : fderiv ℝ (fun x : Spatial => (2 * ‖w‖ ^ 2) • innerSL ℝ x) x =
      (2 * ‖w‖ ^ 2) • (innerSL ℝ : Spatial →L[ℝ] Spatial →L[ℝ] ℝ) :=
    (((innerSL ℝ : Spatial →L[ℝ] Spatial →L[ℝ] ℝ).hasFDerivAt (x := x)).const_smul (2 * ‖w‖ ^ 2)).fderiv
  simp only [spatialHessianMatrix, Matrix.trace, Matrix.diag, h, h₂, ContinuousLinearMap.smul_apply,
    smul_eq_mul, innerSL_apply, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem trace_hessian_axial_pow (w x : Spatial) (m : ℕ) :
    (spatialHessianMatrix (fun y => axial w y ^ m) x).trace =
      ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * axial w x ^ (m - 2)) * ‖w‖ ^ 2 := by
  rw [trace_hessian_pow (contDiff_axial w).contDiffAt, trace_hessian_axial, mul_zero, add_zero]
  simp only [fderiv_axial, (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left]

private theorem trace_hessian_radialQuadratic_pow (w x : Spatial) (n : ℕ) :
    (spatialHessianMatrix (fun y => radialQuadratic w y ^ n) x).trace =
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * radialQuadratic w x ^ (n - 2)) *
        ((2 * ‖w‖ ^ 2) ^ 2 * ‖x‖ ^ 2) + ((n : ℝ) * radialQuadratic w x ^ (n - 1)) * (6 * ‖w‖ ^ 2) := by
  rw [trace_hessian_pow (contDiff_radialQuadratic w).contDiffAt, trace_hessian_radialQuadratic]
  simp only [fderiv_radialQuadratic, mul_pow, ← Finset.mul_sum,
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left]

private theorem trace_hessian_axial_radialProduct (w x : Spatial) (m n : ℕ) :
    (spatialHessianMatrix (fun y => axial w y ^ m * radialQuadratic w y ^ n) x).trace =
      axial w x ^ m * (spatialHessianMatrix (fun y => radialQuadratic w y ^ n) x).trace +
        radialQuadratic w x ^ n * (spatialHessianMatrix (fun y => axial w y ^ m) x).trace +
        2 * (((m : ℝ) * axial w x ^ (m - 1)) * (((n : ℝ) * radialQuadratic w x ^ (n - 1)) * (2 * ‖w‖ ^ 2)) *
          axial w x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hA : ContDiffAt ℝ 2 (axial w) x := (contDiff_axial w).contDiffAt
  have hB : ContDiffAt ℝ 2 (radialQuadratic w) x := (contDiff_radialQuadratic w).contDiffAt
  have hMixed : (∑ i, ⟪w, b i⟫_ℝ * ⟪x, b i⟫_ℝ) = axial w x := by
    have h := congrArg (fun v : Spatial => ⟪w, v⟫_ℝ) (b.sum_repr x)
    simpa only [inner_sum, real_inner_smul_right, b.repr_apply_apply, real_inner_comm (b _) x,
      mul_comm, axial] using h
  rw [trace_hessian_mul (hA.pow m) (hB.pow n),
    fderiv_fun_pow m (hA.differentiableAt (by norm_num)),
    fderiv_fun_pow n (hB.differentiableAt (by norm_num))]
  simp only [ContinuousLinearMap.smul_apply, nsmul_eq_mul, smul_eq_mul, fderiv_axial, fderiv_radialQuadratic]
  congr 2
  calc
    _ = ∑ i, ((m : ℝ) * axial w x ^ (m - 1) * ((n : ℝ) * radialQuadratic w x ^ (n - 1) * (2 * ‖w‖ ^ 2))) *
        (⟪w, b i⟫_ℝ * ⟪x, b i⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum, hMixed]

private theorem trace_hessian_const (c : ℝ) (x : Spatial) :
    (spatialHessianMatrix (fun _ => c) x).trace = 0 := by
  simp [spatialHessianMatrix, Matrix.trace, Matrix.diag]

set_option maxHeartbeats 1800000 in
/-- Each real direction polynomial of the physical Coulomb expansion is
harmonic on all of space, including away from the unit sphere. -/
theorem trace_spatialHessianMatrix_coulombDirectionReal (w x : Spatial) (k : Fin 6) :
    (spatialHessianMatrix (coulombDirectionReal w k) x).trace = 0 := by
  let A := axial w
  let B := radialQuadratic w
  have hA : ContDiffAt ℝ 2 A x := (contDiff_axial w).contDiffAt
  have hB : ContDiffAt ℝ 2 B x := (contDiff_radialQuadratic w).contDiffAt
  have hTerm {F : Spatial → ℝ} (hF : ContDiffAt ℝ 2 F x) (c : ℝ) :
      ContDiffAt ℝ 2 (fun y => c * F y) x := contDiffAt_const.mul hF
  fin_cases k
  · exact trace_hessian_const 1 x
  · change (spatialHessianMatrix (fun y => (-1 : ℝ) * A y) x).trace = 0
    rw [trace_spatialHessianMatrix_const_mul hA, trace_hessian_axial, mul_zero]
  · change (spatialHessianMatrix (fun y => (3 / 2) * A y ^ 2 + (-1 / 2) * B y) x).trace = 0
    rw [trace_spatialHessianMatrix_add (hTerm (hA.pow 2) _) (hTerm hB _),
      trace_spatialHessianMatrix_const_mul (hA.pow 2), trace_spatialHessianMatrix_const_mul hB,
      trace_hessian_axial_pow, trace_hessian_radialQuadratic]
    norm_num
    ring
  · change (spatialHessianMatrix (fun y => (-5 / 2) * A y ^ 3 + (3 / 2) * (A y * B y)) x).trace = 0
    rw [trace_spatialHessianMatrix_add (hTerm (hA.pow 3) _) (hTerm (hA.mul hB) _),
      trace_spatialHessianMatrix_const_mul (hA.pow 3), trace_spatialHessianMatrix_const_mul (hA.mul hB)]
    have h := trace_hessian_axial_radialProduct w x 1 1
    simp only [pow_one] at h
    dsimp only [A, B]
    rw [h]
    simp only [trace_hessian_axial_pow, trace_hessian_axial, trace_hessian_radialQuadratic]
    dsimp only [radialQuadratic]
    norm_num
    ring
  · change (spatialHessianMatrix (fun y => (35 / 8) * A y ^ 4 + (-30 / 8) * (A y ^ 2 * B y) +
        (3 / 8) * B y ^ 2) x).trace = 0
    rw [trace_spatialHessianMatrix_add ((hTerm (hA.pow 4) _).add (hTerm ((hA.pow 2).mul hB) _))
        (hTerm (hB.pow 2) _),
      trace_spatialHessianMatrix_add (hTerm (hA.pow 4) _) (hTerm ((hA.pow 2).mul hB) _),
      trace_spatialHessianMatrix_const_mul (hA.pow 4), trace_spatialHessianMatrix_const_mul ((hA.pow 2).mul hB),
      trace_spatialHessianMatrix_const_mul (hB.pow 2)]
    have h := trace_hessian_axial_radialProduct w x 2 1
    simp only [pow_one] at h
    dsimp only [A, B]
    rw [h]
    simp only [trace_hessian_axial_pow, trace_hessian_radialQuadratic_pow, trace_hessian_radialQuadratic]
    dsimp only [radialQuadratic]
    norm_num
    ring
  · change (spatialHessianMatrix (fun y => (-63 / 8) * A y ^ 5 + (70 / 8) * (A y ^ 3 * B y) +
        (-15 / 8) * (A y * B y ^ 2)) x).trace = 0
    rw [trace_spatialHessianMatrix_add ((hTerm (hA.pow 5) _).add (hTerm ((hA.pow 3).mul hB) _))
        (hTerm (hA.mul (hB.pow 2)) _),
      trace_spatialHessianMatrix_add (hTerm (hA.pow 5) _) (hTerm ((hA.pow 3).mul hB) _),
      trace_spatialHessianMatrix_const_mul (hA.pow 5), trace_spatialHessianMatrix_const_mul ((hA.pow 3).mul hB),
      trace_spatialHessianMatrix_const_mul (hA.mul (hB.pow 2))]
    have h₁ := trace_hessian_axial_radialProduct w x 3 1
    have h₂ := trace_hessian_axial_radialProduct w x 1 2
    simp only [pow_one] at h₁ h₂
    dsimp only [A, B]
    rw [h₁, h₂]
    simp only [trace_hessian_axial_pow, trace_hessian_axial, trace_hessian_radialQuadratic_pow,
      trace_hessian_radialQuadratic]
    dsimp only [radialQuadratic]
    norm_num
    ring

/-- Each exterior extension of a real Coulomb direction coefficient is
harmonic at every nonzero point. -/
theorem trace_exteriorCoulombDirectionReal (w : Spatial) (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (exteriorHomogeneousPotential k.val (coulombDirectionReal w k)) x).trace = 0 :=
  trace_spatialHessianMatrix_exteriorHomogeneousPotential_of_ne_zero k.val hx
    (fun y t _ => coulombDirectionReal_smul w y k t) (contDiff_coulombDirectionReal w k).contDiffAt
    (trace_spatialHessianMatrix_coulombDirectionReal w x k)

/-- Identification of the checked harmonic exterior extension with the
actual physical coefficient at the unit separation direction. -/
theorem exteriorCoulombDirectionReal_eq_physical (w : Spatial) (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    exteriorHomogeneousPotential k.val (coulombDirectionReal w k) x =
      ‖x‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖x‖⁻¹ • x) w k := by
  let r := ‖x‖
  let e := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  have hDecomp : r • e = x := smul_inv_smul₀ hr.ne' x
  have h := (congrArg (coulombDirectionReal w k) hDecomp.symm).trans
    ((coulombDirectionReal_smul w e k r).trans (congrArg (fun t : ℝ => r ^ k.val * t)
      (coulombDirectionReal_of_unit w e he k)))
  change r ^ (-(2 * (k.val : ℤ) + 1)) * coulombDirectionReal w k x =
    r ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff e w k
  rw [h, ← zpow_natCast, ← mul_assoc, ← zpow_add₀ hr.ne']
  have hExp : -(2 * (k.val : ℤ) + 1) + (k.val : ℤ) = -((k.val : ℤ) + 1) := by omega
  rw [hExp]

theorem contDiffOn_exteriorPhysicalCoulombMultipole (w : Spatial) (k : Fin 6) :
    ContDiffOn ℝ 2 (fun x : Spatial =>
      ‖x‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖x‖⁻¹ • x) w k) {x | x ≠ 0} := by
  let ell : ℤ := -(2 * (k.val : ℤ) + 1)
  have hSmooth : ContDiffOn ℝ 2 (exteriorHomogeneousPotential k.val (coulombDirectionReal w k)) {x | x ≠ 0} := by
    intro x hx
    have hx₀ : x ≠ 0 := hx
    have hPow : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (ell : ℝ)) x :=
      (contDiffAt_norm ℝ hx₀).rpow_const_of_ne (norm_ne_zero_iff.mpr hx₀)
    have hR : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ell) x := by
      simpa only [Real.rpow_intCast] using hPow
    exact (hR.mul (contDiff_coulombDirectionReal w k).contDiffAt).contDiffWithinAt
  exact hSmooth.congr fun _ hx => (exteriorCoulombDirectionReal_eq_physical w k hx).symm

/-- The actual radial Coulomb multipole term is harmonic on the punctured
exterior. The direction is normalized only in the physical coefficient. -/
theorem trace_exteriorPhysicalCoulombMultipole (w : Spatial) (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y : Spatial =>
      ‖y‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖y‖⁻¹ • y) w k) x).trace = 0 := by
  have hNear : (fun y : Spatial =>
      ‖y‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖y‖⁻¹ • y) w k) =ᶠ[𝓝 x]
        exteriorHomogeneousPotential k.val (coulombDirectionReal w k) :=
    (isOpen_ne.eventually_mem hx).mono fun _ hy => (exteriorCoulombDirectionReal_eq_physical w k hy).symm
  unfold spatialHessianMatrix
  rw [(hNear.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact trace_exteriorCoulombDirectionReal w k hx

private theorem trace_hessian_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Spatial → ℝ) (x : Spatial) (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    (spatialHessianMatrix (fun y => ∑ i ∈ s, f i y) x).trace =
      ∑ i ∈ s, (spatialHessianMatrix (f i) x).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, trace_hessian_const]
  | insert i s hi ih =>
    have hSmooth : ContDiffAt ℝ 2 (fun y => ∑ j ∈ s, f j y) x := ContDiffAt.sum (fun j _ => hf j)
    simp only [Finset.sum_insert hi]
    rw [trace_spatialHessianMatrix_add (hf i) hSmooth, ih]

/-- The exact exterior coefficient remains harmonic after finite real
weighting of the signed displacement terms. -/
theorem trace_exteriorPhysicalCoulombMultipole_weighted_sum {ι : Type*} [Fintype ι]
    (w : ι → Spatial) (a : ι → ℝ) (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y : Spatial => ∑ i, a i *
      (‖y‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖y‖⁻¹ • y) (w i) k)) x).trace = 0 := by
  let F (i : ι) (y : Spatial) := ‖y‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖y‖⁻¹ • y) (w i) k
  have hSmooth (i : ι) : ContDiffAt ℝ 2 (F i) x :=
    (contDiffOn_exteriorPhysicalCoulombMultipole (w i) k).contDiffAt (isOpen_ne.mem_nhds hx)
  change (spatialHessianMatrix (fun y => ∑ i, a i * F i y) x).trace = 0
  rw [trace_hessian_finset_sum Finset.univ (fun i y => a i * F i y) x
    (fun i => contDiffAt_const.mul (hSmooth i))]
  apply Finset.sum_eq_zero
  intro i _
  have hTrace : (spatialHessianMatrix (F i) x).trace = 0 := trace_exteriorPhysicalCoulombMultipole (w i) k hx
  rw [trace_spatialHessianMatrix_const_mul (hSmooth i), hTrace, mul_zero]

/-- Coulomb cross sums of finite signed charge lists have harmonic
exterior coefficients before any quantum expectation is taken. -/
theorem trace_exteriorPhysicalChargeCoulombMultipole {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (a : ι → Spatial) (b : κ → Spatial) (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y : Spatial => ‖y‖ ^ (-((k.val : ℤ) + 1)) *
      chargeCrossSum q r (fun i j => coulombMultipoleCoeff (‖y‖⁻¹ • y) (b j - a i) k)) x).trace = 0 := by
  have hEq : (fun y : Spatial => ‖y‖ ^ (-((k.val : ℤ) + 1)) *
      chargeCrossSum q r (fun i j => coulombMultipoleCoeff (‖y‖⁻¹ • y) (b j - a i) k)) =
      fun y => ∑ i : ι × κ, (q i.1 * r i.2) *
        (‖y‖ ^ (-((k.val : ℤ) + 1)) * coulombMultipoleCoeff (‖y‖⁻¹ • y) (b i.2 - a i.1) k) := by
    funext y
    rw [Fintype.sum_prod_type]
    simp only [chargeCrossSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [hEq]
  exact trace_exteriorPhysicalCoulombMultipole_weighted_sum (fun i : ι × κ => b i.2 - a i.1)
    (fun i => q i.1 * r i.2) k hx

end Isomerization
