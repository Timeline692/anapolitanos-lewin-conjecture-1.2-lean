import Isomerization.HomogeneousSpatialPolynomial
import Isomerization.QuadrupoleRotationAverage
import Isomerization.ExteriorHarmonicJet
import Isomerization.ExteriorSphericalHessian
import Isomerization.SpatialHessianMatrix
import Mathlib.Analysis.Calculus.Deriv.Mul

open scoped Matrix Matrix.Norms.Elementwise BigOperators InnerProductSpace

noncomputable section
namespace Isomerization.SpatialSO3

local notation "Axes" => (Fin 3 ⊕ Fin 4) × Bool

private def axialCoordinates : (Fin 3 ⊕ Fin 4) → Fin 3 → ℝ
  | .inl i, j => if i = j then 1 else 0
  | .inr i, j => Real.sqrt (1 / 3) *
      (if j = 0 then 1
       else if j = 1 then if i = 0 ∨ i = 1 then 1 else -1
       else if i = 0 ∨ i = 2 then 1 else -1)

private theorem axialCoordinates_unit (k : Fin 3 ⊕ Fin 4) :
    axialCoordinates k 0 ^ 2 + axialCoordinates k 1 ^ 2 + axialCoordinates k 2 ^ 2 = 1 := by
  rcases k with i | i
  · fin_cases i <;> norm_num [axialCoordinates, Fin.ext_iff]
  · have h : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;> norm_num [axialCoordinates, Fin.ext_iff, mul_pow, h]

private def angularSign (k : Axes) : ℝ := if k.2 then 1 else -1

private def axialVelocity (u : Fin 3 → ℝ) (x : Spatial) : Spatial :=
  WithLp.toLp 2 ![u 1 * x 2 - u 2 * x 1, u 2 * x 0 - u 0 * x 2, u 0 * x 1 - u 1 * x 0]

private def axialProjection (u : Fin 3 → ℝ) (x : Spatial) : Spatial :=
  WithLp.toLp 2 fun i => u i * ∑ j, u j * x j

private def rotationVelocity (k : Axes) (x : Spatial) : Spatial :=
  angularSign k • axialVelocity (axialCoordinates k.1) x

private def rotationAcceleration (k : Axes) (x : Spatial) : Spatial :=
  axialProjection (axialCoordinates k.1) x - x

private theorem aboutAxis_apply (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (t : ℝ) (x : Spatial) :
    toIsometry (aboutAxis u hu t) x =
      Real.cos t • x + (1 - Real.cos t) • axialProjection u x + Real.sin t • axialVelocity u x := by
  rw [toIsometry_apply]
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change WithLp.ofLp ((aboutAxis u hu t).val.toEuclideanLin x) = _
  rw [Matrix.ofLp_toEuclideanLin_apply]
  have hMat : (aboutAxis u hu t).val = Real.cos t • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 - Real.cos t) • (show Matrix (Fin 3) (Fin 3) ℝ from fun i j => u i * u j) +
      Real.sin t • !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0] := rfl
  rw [hMat]
  ext i
  fin_cases i <;>
    simp [axialProjection, axialVelocity, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.one_apply, Matrix.cons_val_two, Fin.ext_iff] <;> ring

private theorem weightedRotation_apply (k : Axes) (t : ℝ) (x : Spatial) :
    toIsometry (quadrupoleAverageRotation k t) x =
      Real.cos t • x + (1 - Real.cos t) • axialProjection (axialCoordinates k.1) x +
        Real.sin t • rotationVelocity k x := by
  have h : quadrupoleAverageRotation k t =
      aboutAxis (axialCoordinates k.1) (axialCoordinates_unit k.1) (angularSign k * t) := by
    rcases k with ⟨i | i, b⟩ <;> cases b <;>
      simp only [quadrupoleAverageRotation, angularSign, Bool.false_eq_true, if_false, if_true,
        neg_one_mul, one_mul] <;> rfl
  rw [h, aboutAxis_apply]
  rcases k with ⟨i, b⟩
  cases b <;>
    simp [angularSign, rotationVelocity, Real.cos_neg, Real.sin_neg]

private theorem hasDerivAt_weightedRotation (k : Axes) (x : Spatial) (t : ℝ) :
    HasDerivAt (fun s => toIsometry (quadrupoleAverageRotation k s) x)
      (-Real.sin t • x + Real.sin t • axialProjection (axialCoordinates k.1) x +
        Real.cos t • rotationVelocity k x) t := by
  simp_rw [weightedRotation_apply]
  simpa only [neg_neg] using (((Real.hasDerivAt_cos t).smul_const x).add
    (((Real.hasDerivAt_cos t).const_sub 1).smul_const
      (axialProjection (axialCoordinates k.1) x))).add
        ((Real.hasDerivAt_sin t).smul_const (rotationVelocity k x))

private theorem weightedRotation_secondJet (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f)
    (k : Axes) (x : Spatial) :
    deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) x))) 0 =
      fderiv ℝ (fderiv ℝ f) x (rotationVelocity k x) (rotationVelocity k x) +
      fderiv ℝ f x (rotationAcceleration k x) := by
  let γ (t : ℝ) := toIsometry (quadrupoleAverageRotation k t) x
  let v (t : ℝ) := -Real.sin t • x + Real.sin t • axialProjection (axialCoordinates k.1) x +
    Real.cos t • rotationVelocity k x
  have hγ (t : ℝ) : HasDerivAt γ (v t) t := hasDerivAt_weightedRotation k x t
  have hγ₀ : γ 0 = x := by
    simp [γ, weightedRotation_apply]
  have hv₀ : v 0 = rotationVelocity k x := by simp [v]
  have hv : HasDerivAt v (rotationAcceleration k x) 0 := by
    have h := (((Real.hasDerivAt_sin 0).neg.smul_const x).add
      ((Real.hasDerivAt_sin 0).smul_const (axialProjection (axialCoordinates k.1) x))).add
        ((Real.hasDerivAt_cos 0).smul_const (rotationVelocity k x))
    simpa [v, rotationAcceleration, sub_eq_add_neg, add_comm] using h
  have hD : deriv (f ∘ γ) = fun t => fderiv ℝ f (γ t) (v t) := by
    funext t
    exact (((hf.differentiable (by norm_num) (γ t)).hasFDerivAt).comp_hasDerivAt t
      (hγ t)).deriv
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := (((hF.differentiable (by norm_num) (γ 0)).hasFDerivAt).comp_hasDerivAt _ (hγ 0)).clm_apply hv
  change deriv (deriv (f ∘ γ)) 0 = _
  rw [hD]
  simpa only [Function.comp_apply, hγ₀, hv₀] using h.deriv

private theorem sum_fin_four {E : Type*} [AddCommMonoid E] (f : Fin 4 → E) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  abel

private theorem fin_three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem inv_sqrt_three_sq : (Real.sqrt (3 : ℝ))⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private theorem weightedRotation_acceleration_average (x : Spatial) :
    ∑ k, quadrupoleAverageWeight k • rotationAcceleration k x = (-2 / 3 : ℝ) • x := by
  ext i
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ k, quadrupoleAverageWeight k • rotationAcceleration k x) =
    ((-2 / 3 : ℝ) • x) i
  rw [map_sum]
  simp only [PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    rotationAcceleration, axialProjection, PiLp.toLp_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, quadrupoleAverageWeight]
  simp only [Fin.sum_univ_three, sum_fin_four]
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    norm_num [axialCoordinates, Fin.ext_iff] <;>
    ring_nf <;> norm_num [inv_sqrt_three_sq] <;> ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private theorem weightedRotation_velocityCovariance (x : Spatial) (i j : Fin 3) :
    ∑ k, quadrupoleAverageWeight k * (rotationVelocity k x i * rotationVelocity k x j) =
      ((if i = j then ‖x‖ ^ 2 else 0) - x i * x j) / 3 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, quadrupoleAverageWeight, rotationVelocity, angularSign,
    Bool.false_eq_true, if_false, if_true, PiLp.smul_apply, smul_eq_mul, one_mul, neg_one_mul,
    axialVelocity, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_three, sum_fin_four]
  rcases fin_three_cases i with rfl | rfl | rfl <;>
    rcases fin_three_cases j with rfl | rfl | rfl <;>
    norm_num [axialCoordinates, Fin.ext_iff, Matrix.cons_val_two] <;>
    ring_nf <;> norm_num [inv_sqrt_three_sq] <;> ring

private theorem spatial_bilinear_coordinates (H : Spatial →L[ℝ] Spatial →L[ℝ] ℝ)
    (v : Spatial) : H v v = ∑ i, ∑ j,
      v i * v j * H (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hBasis : (∑ i, v i • b i) = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  change H v v = ∑ i, ∑ j, v i * v j * H (b i) (b j)
  calc
    H v v = H (∑ i, v i • b i) (∑ j, v j • b j) := by rw [hBasis]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The actual weighted rotation flows induce one third of the spatial
angular Laplacian on every twice continuously differentiable function. -/
theorem quadrupoleAverage_angularCasimir (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f) (x : Spatial) :
    ∑ k, quadrupoleAverageWeight k *
      deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) x))) 0 =
      (‖x‖ ^ 2 * (spatialHessianMatrix f x).trace - fderiv ℝ (fderiv ℝ f) x x x -
        2 * fderiv ℝ f x x) / 3 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  let D := fderiv ℝ f x
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hAccel : ∑ k, quadrupoleAverageWeight k * D (rotationAcceleration k x) =
      (-2 / 3 : ℝ) * D x := by
    have h := congrArg (fun v => D v) (weightedRotation_acceleration_average x)
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hHess : ∑ k, quadrupoleAverageWeight k * H (rotationVelocity k x) (rotationVelocity k x) =
      (‖x‖ ^ 2 * (spatialHessianMatrix f x).trace - H x x) / 3 := by
    calc
      _ = ∑ k, ∑ i, ∑ j, quadrupoleAverageWeight k *
          (rotationVelocity k x i * rotationVelocity k x j * H (b i) (b j)) := by
            simp only [b, spatial_bilinear_coordinates, Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, quadrupoleAverageWeight k *
          (rotationVelocity k x i * rotationVelocity k x j * H (b i) (b j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            exact Finset.sum_comm
      _ = ∑ i, ∑ j, ((if i = j then ‖x‖ ^ 2 else 0) - x i * x j) / 3 * H (b i) (b j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [← weightedRotation_velocityCovariance x i j, Finset.sum_mul]
            simp only [mul_assoc]
      _ = _ := by
        rw [spatial_bilinear_coordinates H x]
        simp only [Matrix.trace, Matrix.diag, spatialHessianMatrix, Fin.sum_univ_three]
        norm_num [Fin.ext_iff, b, H]
        ring
  simp_rw [weightedRotation_secondJet f hf, mul_add]
  rw [Finset.sum_add_distrib]
  change (∑ k, quadrupoleAverageWeight k * H (rotationVelocity k x) (rotationVelocity k x)) +
    (∑ k, quadrupoleAverageWeight k * D (rotationAcceleration k x)) = _
  rw [hHess, hAccel]
  change (‖x‖ ^ 2 * (spatialHessianMatrix f x).trace - H x x) / 3 + (-2 / 3 : ℝ) * D x =
    (‖x‖ ^ 2 * (spatialHessianMatrix f x).trace - H x x - 2 * D x) / 3
  ring

/-- Every smooth homogeneous harmonic function has the expected angular
eigenvalue for the weighted rotations used in the Haar test. -/
theorem quadrupoleAverage_eigenvalue_of_homogeneous_harmonic {n : ℕ}
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f)
    (hHom : ∀ x : Spatial, ∀ t : ℝ, 0 < t → f (t • x) = t ^ n * f x)
    (hHarm : ∀ x, (spatialHessianMatrix f x).trace = 0) (x : Spatial) (hx : x ≠ 0) :
    ∑ k, quadrupoleAverageWeight k *
      deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) x))) 0 =
      -((n : ℝ) * ((n : ℝ) + 1) / 3) * f x := by
  have hD (y : Spatial) : DifferentiableAt ℝ f y := hf.differentiable (by norm_num) y
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hEuler (y : Spatial) : fderiv ℝ f y y = (n : ℝ) * f y := by
    have h := euler_fderiv_of_zpow_homogeneous (k := (n : ℤ)) (hD y) (by
      intro t ht
      simpa only [zpow_natCast] using hHom y t ht)
    exact_mod_cast h
  have hH := radial_hessian_of_euler hx (hD x) (hF.differentiable (by norm_num) x)
    (fun y _ => hEuler y) x
  rw [quadrupoleAverage_angularCasimir f hf x, hHarm x, hH, hEuler]
  ring

/-- In particular, diagonal harmonic tensors of every degree satisfy the
weighted rotation eigenvalue identity. -/
theorem quadrupoleAverage_eigenvalue_of_harmonic_tensor {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (x : Spatial) (hx : x ≠ 0) :
    ∑ k, quadrupoleAverageWeight k *
      deriv (deriv (fun t => A (fun _ => toIsometry (quadrupoleAverageRotation k t) x))) 0 =
      -((n : ℝ) * ((n : ℝ) + 1) / 3) * A (fun _ => x) := by
  apply quadrupoleAverage_eigenvalue_of_homogeneous_harmonic (f := fun y => A (fun _ => y))
    (A.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)) _ hHarm x hx
  intro y t _
  exact diagonal_tensor_smul A y t

/-- The weighted second derivative of a homogeneous harmonic polynomial
in its direction is the angular eigenvalue times its value. -/
theorem quadrupoleAverage_eigenvalue_of_harmonic_polynomial {n : ℕ}
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous n)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => MvPolynomial.eval (fun i => y i) p) x).trace = 0)
    (x : Spatial) (hx : x ≠ 0) :
    ∑ k, quadrupoleAverageWeight k *
      deriv (deriv (fun t => MvPolynomial.eval
        (fun i => toIsometry (quadrupoleAverageRotation k t) x i) p)) 0 =
      -((n : ℝ) * ((n : ℝ) + 1) / 3) * MvPolynomial.eval (fun i => x i) p := by
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hp
  have hP : (fun y : Spatial => A (fun _ => y)) = (fun y => MvPolynomial.eval (fun i => y i) p) :=
    funext hA
  have hAharm : ∀ y, (spatialHessianMatrix (fun z : Spatial => A (fun _ => z)) y).trace = 0 := by
    simpa only [hP] using hHarm
  simpa only [hA] using quadrupoleAverage_eigenvalue_of_harmonic_tensor A hAharm x hx

end Isomerization.SpatialSO3
