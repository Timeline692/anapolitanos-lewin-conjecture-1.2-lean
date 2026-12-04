import Isomerization.ExteriorRadialHessian
import Isomerization.ExteriorDispersionTrace

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

private theorem norm_sq_rpow_eq {E : Type*} [NormedAddCommGroup E] (y : E) (p : ℝ) :
    (‖y‖ ^ (2 : ℕ)) ^ p = ‖y‖ ^ (2 * p) := by
  calc
    _ = ((‖y‖ : ℝ) ^ (2 : ℝ)) ^ p := congrArg (fun r : ℝ => r ^ p) (Real.rpow_two ‖y‖).symm
    _ = _ := (Real.rpow_mul (norm_nonneg y) 2 p).symm

private theorem hasFDerivAt_norm_rpow (ℓ : ℝ) {x : Spatial} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Spatial => ‖y‖ ^ ℓ) ((ℓ * ‖x‖ ^ (ℓ - 2)) • innerSL ℝ x) x := by
  have hExp : 2 * (ℓ / 2 - 1) = ℓ - 2 := by ring
  simpa only [norm_sq_rpow_eq, hExp] using hasFDerivAt_norm_rpow_of_ne_zero ℓ hx

private theorem fderiv_fderiv_norm_rpow_apply (ℓ : ℝ) {x : Spatial} (hx : x ≠ 0) (u v : Spatial) :
    fderiv ℝ (fderiv ℝ (fun y : Spatial => ‖y‖ ^ ℓ)) x u v =
      ℓ * (ℓ - 2) * ‖x‖ ^ (ℓ - 4) * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) +
        ℓ * ‖x‖ ^ (ℓ - 2) * ⟪u, v⟫_ℝ := by
  let A (y : Spatial) := ℓ * ‖y‖ ^ (ℓ - 2)
  have hNear : fderiv ℝ (fun y : Spatial => ‖y‖ ^ ℓ) =ᶠ[𝓝 x]
      fun y => A y • innerSL ℝ y :=
    (isOpen_ne.eventually_mem hx).mono fun _ hy => (hasFDerivAt_norm_rpow ℓ hy).fderiv
  have hExp : ℓ - 2 - 2 = ℓ - 4 := by ring
  have hA : HasFDerivAt A ((ℓ * (ℓ - 2) * ‖x‖ ^ (ℓ - 4)) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_norm_rpow (ℓ - 2) hx).const_mul ℓ
    simpa only [A, hExp, smul_smul, mul_assoc] using h
  have hLinear : HasFDerivAt (fun y : Spatial => innerSL ℝ y) (innerSL ℝ (E := Spatial)) x :=
    (innerSL ℝ (E := Spatial)).hasFDerivAt
  rw [((hA.fun_smul hLinear).congr_of_eventuallyEq hNear).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply, A]
  ring

/-- The three-dimensional Laplacian of a real radial power off the origin. -/
theorem trace_spatialHessianMatrix_norm_rpow (ℓ : ℝ) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y => ‖y‖ ^ ℓ) x).trace = ℓ * (ℓ + 1) * ‖x‖ ^ (ℓ - 2) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hSq : ∑ i, ⟪x, b i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_inner_left x
  have hExp : ℓ - 4 + 2 = ℓ - 2 := by ring
  have hRadius : ‖x‖ ^ (ℓ - 4) * ‖x‖ ^ (2 : ℕ) = ‖x‖ ^ (ℓ - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hx), hExp]
  change (∑ i, fderiv ℝ (fderiv ℝ (fun y : Spatial => ‖y‖ ^ ℓ)) x (b i) (b i)) = _
  simp only [fderiv_fderiv_norm_rpow_apply ℓ hx, ← pow_two, real_inner_self_eq_norm_sq, b.norm_eq_one,
    one_pow, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hSq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [mul_assoc (ℓ * (ℓ - 2)), hRadius]
  ring

/-- The Laplacian of the inverse-sixth radial buffer is `30/r⁸`. -/
theorem trace_spatialHessianMatrix_inverseSixth {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y => ‖y‖ ^ (-6 : ℤ)) x).trace = 30 / ‖x‖ ^ (8 : ℕ) := by
  have h := trace_spatialHessianMatrix_norm_rpow (-6) hx
  have h₁ : (fun y : Spatial => ‖y‖ ^ (-6 : ℝ)) = (fun y => ‖y‖ ^ (-6 : ℤ)) := by
    funext y
    rw [← Real.rpow_intCast]
    norm_num
  have h₂ : (-6 : ℝ) - 2 = ((-8 : ℤ) : ℝ) := by norm_num
  rw [h₁, h₂, Real.rpow_intCast, zpow_neg] at h
  rw [h, div_eq_mul_inv]
  change (-6 : ℝ) * (-6 + 1) * (‖x‖ ^ (8 : ℕ))⁻¹ = 30 * (‖x‖ ^ (8 : ℕ))⁻¹
  norm_num

/-- The Laplacian of the inverse-seventh remainder is `42/r⁹`. -/
theorem trace_spatialHessianMatrix_inverseSeventh {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (fun y => ‖y‖ ^ (-7 : ℤ)) x).trace = 42 / ‖x‖ ^ (9 : ℕ) := by
  have h := trace_spatialHessianMatrix_norm_rpow (-7) hx
  have h₁ : (fun y : Spatial => ‖y‖ ^ (-7 : ℝ)) = (fun y => ‖y‖ ^ (-7 : ℤ)) := by
    funext y
    rw [← Real.rpow_intCast]
    norm_num
  have h₂ : (-7 : ℝ) - 2 = ((-9 : ℤ) : ℝ) := by norm_num
  rw [h₁, h₂, Real.rpow_intCast, zpow_neg] at h
  rw [h, div_eq_mul_inv]
  change (-7 : ℝ) * (-7 + 1) * (‖x‖ ^ (9 : ℕ))⁻¹ = 42 * (‖x‖ ^ (9 : ℕ))⁻¹
  norm_num

private theorem contDiffAt_norm_zpow (n : ℤ) {x : Spatial} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ n) x := by
  have h : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (n : ℝ)) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  simpa only [Real.rpow_intCast] using h

theorem trace_spatialHessianMatrix_add {f g : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (spatialHessianMatrix (fun y => f y + g y) x).trace =
      (spatialHessianMatrix f x).trace + (spatialHessianMatrix g x).trace := by
  have hNear : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ g y :=
    ((hf.eventually (by simp)).and (hg.eventually (by simp))).mono fun y hy =>
      ((hy.1.differentiableAt (by norm_num)).hasFDerivAt.add
        (hy.2.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hF := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hG := (hg.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hSecond : fderiv ℝ (fun y => fderiv ℝ f y + fderiv ℝ g y) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := (hF.hasFDerivAt.add hG.hasFDerivAt).fderiv
  simp only [spatialHessianMatrix, hNear.fderiv_eq, hSecond,
    ContinuousLinearMap.add_apply, Matrix.trace, Matrix.diag, Finset.sum_add_distrib]

theorem trace_spatialHessianMatrix_const_mul {f : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    (spatialHessianMatrix (fun y => c * f y) x).trace = c * (spatialHessianMatrix f x).trace := by
  have hNear : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 x] fun y => c • fderiv ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => fderiv_const_mul (hy.differentiableAt (by norm_num)) c
  have hF := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hSecond : fderiv ℝ (fun y => c • fderiv ℝ f y) x = c • fderiv ℝ (fderiv ℝ f) x :=
    (hF.hasFDerivAt.const_smul c).fderiv
  simp only [spatialHessianMatrix, hNear.fderiv_eq, hSecond,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]

/-- A homogeneous harmonic interior potential has a harmonic exterior
extension at every nonzero point, without a unit-radius restriction. -/
theorem trace_spatialHessianMatrix_exteriorHomogeneousPotential_of_ne_zero (n : ℕ)
    {P : Spatial → ℝ} {x : Spatial} (hx : x ≠ 0)
    (hHom : ∀ (y : Spatial) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    (hP : ContDiffAt ℝ 2 P x) (hTraceP : (spatialHessianMatrix P x).trace = 0) :
    (spatialHessianMatrix (exteriorHomogeneousPotential n P) x).trace = 0 := by
  let ell : ℝ := (-(2 * (n : ℤ) + 1) : ℤ)
  let R (y : Spatial) := ‖y‖ ^ ell
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let c := ell * ‖x‖ ^ (ell - 2)
  have hR : ContDiffAt ℝ 2 R x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hExterior : exteriorHomogeneousPotential n P = fun y => R y * P y := by
    funext y
    simp only [exteriorHomogeneousPotential, R, ell, Real.rpow_intCast]
  have hRadial : ∑ i, fderiv ℝ (fderiv ℝ R) x (b i) (b i) = ell * (ell + 1) * ‖x‖ ^ (ell - 2) :=
    trace_spatialHessianMatrix_norm_rpow ell hx
  have hD (u : Spatial) : fderiv ℝ R x u = c * ⟪x, u⟫_ℝ :=
    congrArg (fun L : Spatial →L[ℝ] ℝ => L u) (hasFDerivAt_norm_rpow ell hx).fderiv
  have hMixed : (∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ P x (b i)) = fderiv ℝ P x x := by
    have h := congrArg (fun y : Spatial => fderiv ℝ P x y) (b.sum_repr x)
    simpa only [map_sum, map_smul, smul_eq_mul, b.repr_apply_apply, real_inner_comm] using h
  have hEuler : fderiv ℝ P x x = (n : ℝ) * P x := by
    have h := euler_fderiv_of_zpow_homogeneous (k := (n : ℤ)) (hP.differentiableAt (by norm_num))
      (fun t ht => by rw [zpow_natCast]; exact hHom x t ht)
    simpa only [Int.cast_natCast] using h
  have hDiag (i : Fin 3) :
      fderiv ℝ (fderiv ℝ (fun y => R y * P y)) x (b i) (b i) =
        R x * fderiv ℝ (fderiv ℝ P) x (b i) (b i) + P x * fderiv ℝ (fderiv ℝ R) x (b i) (b i) +
          (2 * c) * (⟪x, b i⟫_ℝ * fderiv ℝ P x (b i)) := by
    rw [fderiv_fderiv_mul_apply_of_contDiffAt hR hP, hD]
    ring
  have hTraceP' : ∑ i, fderiv ℝ (fderiv ℝ P) x (b i) (b i) = 0 := hTraceP
  rw [hExterior]
  change (∑ i, fderiv ℝ (fderiv ℝ (fun y => R y * P y)) x (b i) (b i)) = 0
  simp only [hDiag, Finset.sum_add_distrib, ← Finset.mul_sum, hTraceP', hRadial, hMixed, hEuler, mul_zero, zero_add]
  dsimp only [c]
  have hEll : ell + 1 + 2 * (n : ℝ) = 0 := by
    dsimp only [ell]
    push_cast
    ring
  linear_combination (ell * ‖x‖ ^ (ell - 2) * P x) * hEll

variable {H : Type*} [NormedAddCommGroup H]

/-- The exterior Coulomb upper envelope, including the inverse-sixth buffer. -/
def bufferedExteriorTrial (P : Spatial → ℝ) (Z : Spatial → H) (C α : ℝ) (y : Spatial) : ℝ :=
  ((P y + (-1 : ℝ) * ‖Z y‖ ^ 2) + C * ‖y‖ ^ (-7 : ℤ)) + α * ‖y‖ ^ (-6 : ℤ)

theorem bufferedExteriorTrial_apply (P : Spatial → ℝ) (Z : Spatial → H) (C α : ℝ) (x : Spatial) :
    bufferedExteriorTrial P Z C α x = P x - ‖Z x‖ ^ 2 + C / ‖x‖ ^ (7 : ℕ) + α / ‖x‖ ^ (6 : ℕ) := by
  simp only [bufferedExteriorTrial, neg_mul, one_mul, zpow_neg, div_eq_mul_inv, sub_eq_add_neg]
  rfl

variable [InnerProductSpace ℝ H]

theorem contDiffOn_bufferedExteriorTrial (P : Spatial → ℝ) (Z : Spatial → H) (C α : ℝ)
    (hP : ContDiffOn ℝ 2 P {x | x ≠ 0}) (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) :
    ContDiffOn ℝ 2 (bufferedExteriorTrial P Z C α) {x | x ≠ 0} := by
  have h₇ : ContDiffOn ℝ 2 (fun y : Spatial => C * ‖y‖ ^ (-7 : ℤ)) {x | x ≠ 0} :=
    fun x hx => (contDiffAt_const.mul (contDiffAt_norm_zpow (-7) hx)).contDiffWithinAt
  have h₆ : ContDiffOn ℝ 2 (fun y : Spatial => α * ‖y‖ ^ (-6 : ℤ)) {x | x ≠ 0} :=
    fun x hx => (contDiffAt_const.mul (contDiffAt_norm_zpow (-6) hx)).contDiffWithinAt
  exact ((hP.add (contDiffOn_const.mul (hZ.norm_sq ℝ))).add h₇).add h₆

/-- The normalized trace of the buffered trial envelope is bounded above
by the linear loss from the dispersion term and the constant error term. -/
theorem bufferedExteriorTrial_normalized_trace_le
    (P : Spatial → ℝ) (Z : Spatial → H) (C α b : ℝ)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0}) {x : Spatial} (hx : x ≠ 0)
    (hP : ContDiffAt ℝ 2 P x) (hPTrace : (spatialHessianMatrix P x).trace = 0)
    (hH : ∑ i, fderiv ℝ (fderiv ℝ Z) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hEuler : fderiv ℝ Z x x = (-3 : ℝ) • Z x)
    (hB : b ≤ ‖x‖ ^ (6 : ℕ) * ‖Z x‖ ^ 2) :
    ‖x‖ ^ (9 : ℕ) * (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace ≤
      (30 * α - 18 * b) * ‖x‖ + 42 * C := by
  have hZAt := (hZ.contDiffAt (isOpen_ne.mem_nhds hx)).norm_sq ℝ
  have hN₇ := contDiffAt_norm_zpow (-7) hx
  have hN₆ := contDiffAt_norm_zpow (-6) hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let T := (spatialHessianMatrix (fun y => ‖Z y‖ ^ 2) x).trace
  have hDisp : 18 * b * ‖x‖ ≤ ‖x‖ ^ (9 : ℕ) * T := by
    calc
      _ ≤ 18 * (‖x‖ ^ (6 : ℕ) * ‖Z x‖ ^ 2) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) hr.le
      _ = ‖x‖ ^ (9 : ℕ) * (18 * ‖Z x‖ ^ 2 / ‖x‖ ^ 2) := by
        field_simp [hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (trace_spatialHessianMatrix_dispersion_ge Z hZ hx hH hEuler)
        (pow_nonneg hr.le _)
  let F (y : Spatial) := P y + (-1 : ℝ) * ‖Z y‖ ^ 2
  let G (y : Spatial) := F y + C * ‖y‖ ^ (-7 : ℤ)
  have hZD : ContDiffAt ℝ 2 (fun y => (-1 : ℝ) * ‖Z y‖ ^ 2) x := contDiffAt_const.mul hZAt
  have hC₇ : ContDiffAt ℝ 2 (fun y : Spatial => C * ‖y‖ ^ (-7 : ℤ)) x := contDiffAt_const.mul hN₇
  have hA₆ : ContDiffAt ℝ 2 (fun y : Spatial => α * ‖y‖ ^ (-6 : ℤ)) x := contDiffAt_const.mul hN₆
  have hF : ContDiffAt ℝ 2 F x := hP.add hZD
  have hG : ContDiffAt ℝ 2 G x := hF.add hC₇
  change ‖x‖ ^ (9 : ℕ) * (spatialHessianMatrix (fun y => G y + α * ‖y‖ ^ (-6 : ℤ)) x).trace ≤ _
  rw [trace_spatialHessianMatrix_add hG hA₆, trace_spatialHessianMatrix_const_mul hN₆ α,
    trace_spatialHessianMatrix_inverseSixth hx]
  change ‖x‖ ^ (9 : ℕ) * ((spatialHessianMatrix (fun y => F y + C * ‖y‖ ^ (-7 : ℤ)) x).trace + _) ≤ _
  rw [trace_spatialHessianMatrix_add hF hC₇, trace_spatialHessianMatrix_const_mul hN₇ C,
    trace_spatialHessianMatrix_inverseSeventh hx]
  change ‖x‖ ^ (9 : ℕ) * (((spatialHessianMatrix (fun y => P y + (-1 : ℝ) * ‖Z y‖ ^ 2) x).trace + _) + _) ≤ _
  rw [trace_spatialHessianMatrix_add hP hZD, trace_spatialHessianMatrix_const_mul hZAt,
    hPTrace, zero_add]
  change ‖x‖ ^ (9 : ℕ) * (((-1 : ℝ) * T + C * (42 / ‖x‖ ^ (9 : ℕ))) + α * (30 / ‖x‖ ^ (8 : ℕ))) ≤ _
  have hExact : ‖x‖ ^ (9 : ℕ) * (((-1 : ℝ) * T + C * (42 / ‖x‖ ^ (9 : ℕ))) + α * (30 / ‖x‖ ^ (8 : ℕ))) =
      -(‖x‖ ^ (9 : ℕ) * T) + 42 * C + 30 * α * ‖x‖ := by
    field_simp [hr.ne']
  rw [hExact]
  linarith only [hDisp]

/-- The trace radius depends only on the scalar lower and upper bounds. -/
def bufferedExteriorTrialTraceRadius (C α b R₀ : ℝ) : ℝ :=
  max (max R₀ 1) (42 * |C| / (18 * b - 30 * α) + 1)

/-- The buffered exterior trial is strictly superharmonic beyond the trace
radius whenever `30 α < 18 b`. The same radius works for every field with
the same scalar bounds. -/
theorem bufferedExteriorTrial_negative_trace_of_radius_le
    (P : Spatial → ℝ) (Z : Spatial → H) (C α b R₀ : ℝ)
    (hMargin : 30 * α < 18 * b)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0})
    (hP : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 P x)
    (hPTrace : ∀ x, x ≠ 0 → (spatialHessianMatrix P x).trace = 0)
    (hH : ∀ x, x ≠ 0 → ∑ i, fderiv ℝ (fderiv ℝ Z) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hEuler : ∀ x, x ≠ 0 → fderiv ℝ Z x x = (-3 : ℝ) • Z x)
    (hB : ∀ x, R₀ ≤ ‖x‖ → b ≤ ‖x‖ ^ (6 : ℕ) * ‖Z x‖ ^ 2)
    {x : Spatial} (hx : bufferedExteriorTrialTraceRadius C α b R₀ ≤ ‖x‖) :
    (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace < 0 := by
  let m := 18 * b - 30 * α
  have hm : 0 < m := sub_pos.mpr hMargin
  change max (max R₀ 1) (42 * |C| / m + 1) ≤ ‖x‖ at hx
  have hr : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right R₀ 1).trans ((le_max_left _ _).trans hx))
  have hx₀ : x ≠ 0 := norm_pos_iff.mp hr
  have hTrace := bufferedExteriorTrial_normalized_trace_le P Z C α b hZ hx₀ (hP x hx₀) (hPTrace x hx₀)
    (hH x hx₀) (hEuler x hx₀) (hB x ((le_max_left R₀ 1).trans ((le_max_left _ _).trans hx)))
  have hScale : 42 * C < m * ‖x‖ := calc
    _ ≤ 42 * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num)
    _ < m * (42 * |C| / m + 1) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hm.ne']
      linarith only [hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right (max R₀ 1) _).trans hx) hm.le
  have hNeg : ‖x‖ ^ (9 : ℕ) * (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace < 0 :=
    hTrace.trans_lt (by dsimp [m] at hScale; linarith only [hScale])
  exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg (pow_nonneg hr.le _) h)) hNeg

/-- Existence form of the uniform radius for strict superharmonicity. -/
theorem bufferedExteriorTrial_eventually_negative_trace
    (P : Spatial → ℝ) (Z : Spatial → H) (C α b R₀ : ℝ)
    (hMargin : 30 * α < 18 * b)
    (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0})
    (hP : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 P x)
    (hPTrace : ∀ x, x ≠ 0 → (spatialHessianMatrix P x).trace = 0)
    (hH : ∀ x, x ≠ 0 → ∑ i, fderiv ℝ (fderiv ℝ Z) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hEuler : ∀ x, x ≠ 0 → fderiv ℝ Z x x = (-3 : ℝ) • Z x)
    (hB : ∀ x, R₀ ≤ ‖x‖ → b ≤ ‖x‖ ^ (6 : ℕ) * ‖Z x‖ ^ 2) :
    ∃ R, max R₀ 1 ≤ R ∧ ∀ x, R ≤ ‖x‖ → (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace < 0 :=
  ⟨bufferedExteriorTrialTraceRadius C α b R₀, le_max_left _ _,
    fun _ hx => bufferedExteriorTrial_negative_trace_of_radius_le P Z C α b R₀
      hMargin hZ hP hPTrace hH hEuler hB hx⟩

end Isomerization
