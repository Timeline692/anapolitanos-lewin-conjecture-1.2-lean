import Isomerization.FragmentTranslationChangeOfVariables
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Function MeasureTheory Metric Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The one-electron Jacobian determinant of the exact fragment translation. -/
def fragmentTranslationSingleJacobian (r : ℝ) (c y : ι → Spatial) (x : Spatial) : ℝ :=
  (fderiv ℝ (fragmentTranslationMap r c y) x).det

theorem contDiff_fragmentTranslationSingleJacobian (r : ℝ) (c y : ι → Spatial) :
    ContDiff ℝ ∞ (fragmentTranslationSingleJacobian r c y) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M (x : Spatial) := LinearMap.toMatrix b b (fderiv ℝ (fragmentTranslationMap r c y) x).toLinearMap
  have hM (i j : Fin 3) (x : Spatial) : M x i j = (fderiv ℝ (fragmentTranslationMap r c y) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) i := by
    simp only [M, b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  have hD : ContDiff ℝ ∞ (fderiv ℝ (fragmentTranslationMap r c y)) :=
    (contDiff_fragmentTranslationMap r c y).fderiv_right (by simp)
  have hEntry (i j : Fin 3) : ContDiff ℝ ∞ (fun x => M x i j) := by
    simp only [hM]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hD.clm_apply contDiff_const)
  have hDet : fragmentTranslationSingleJacobian r c y = fun x => (M x).det := by
    funext x
    exact (LinearMap.det_toMatrix b _).symm
  rw [hDet]
  simp only [Matrix.det_fin_three]
  exact (((((hEntry 0 0).mul (hEntry 1 1)).mul (hEntry 2 2)).sub
    (((hEntry 0 0).mul (hEntry 1 2)).mul (hEntry 2 1))).sub
    (((hEntry 0 1).mul (hEntry 1 0)).mul (hEntry 2 2))).add
    (((hEntry 0 1).mul (hEntry 1 2)).mul (hEntry 2 0)) |>.add
    (((hEntry 0 2).mul (hEntry 1 0)).mul (hEntry 2 1)) |>.sub
    (((hEntry 0 2).mul (hEntry 1 1)).mul (hEntry 2 0))

private theorem log_fragmentTranslationJacobian_eq_sum (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    (fun x : Positions n => Real.log (fragmentTranslationJacobian r c y x)) =
      fun x => ∑ i, Real.log (fragmentTranslationSingleJacobian r c y (x i)) := by
  funext x
  exact Real.log_prod Finset.univ (fun i => fragmentTranslationSingleJacobian r c y (x i))
    (fun i _ => (hJ (x i)).ne')

theorem contDiff_log_fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    ContDiff ℝ ∞ (fun x : Positions n => Real.log (fragmentTranslationJacobian r c y x)) := by
  rw [log_fragmentTranslationJacobian_eq_sum r c y hJ]
  exact ContDiff.sum fun i _ => (((contDiff_fragmentTranslationSingleJacobian r c y).log
    (fun z => (hJ z).ne')).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) i).contDiff)

theorem contDiff_fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    ContDiff ℝ ∞ (fragmentTranslationJacobian (n := n) r c y) := by
  have h : (fun x : Positions n => Real.exp (Real.log (fragmentTranslationJacobian r c y x))) =
      fragmentTranslationJacobian r c y := by
    funext x
    exact Real.exp_log (fragmentTranslationJacobian_pos r c y hJ x)
  rw [← h]
  exact (contDiff_log_fragmentTranslationJacobian r c y hJ).exp

/-- The positive square-root amplitude on the full electron configuration is smooth. -/
theorem contDiff_sqrt_fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    ContDiff ℝ ∞ (fun x : Positions n => Real.sqrt (fragmentTranslationJacobian r c y x)) :=
  (contDiff_fragmentTranslationJacobian r c y hJ).sqrt
    (fun x => (fragmentTranslationJacobian_pos r c y hJ x).ne')

theorem fderiv_fragmentTranslationPositions_apply_single (r : ℝ) (c y : ι → Spatial)
    (x : Positions n) (i : Fin n) (v : Spatial) :
    fderiv ℝ (fragmentTranslationPositions r c y) x (Pi.single i v) =
      Pi.single i (fderiv ℝ (fragmentTranslationMap r c y) (x i) v) := by
  rw [fderiv_fragmentTranslationPositions]
  funext k
  change fderiv ℝ (fragmentTranslationMap r c y) (x k) ((Pi.single i v : Positions n) k) = _
  by_cases hk : k = i
  · subst k
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hk, map_zero]

theorem fderiv_log_fragmentTranslationJacobian_apply_single (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (x : Positions n) (i : Fin n) (v : Spatial) :
    fderiv ℝ (fun z : Positions n => Real.log (fragmentTranslationJacobian r c y z)) x (Pi.single i v) =
      fderiv ℝ (fun z : Spatial => Real.log (fragmentTranslationSingleJacobian r c y z)) (x i) v := by
  let L := fun z : Spatial => Real.log (fragmentTranslationSingleJacobian r c y z)
  have hL : Differentiable ℝ L := ((contDiff_fragmentTranslationSingleJacobian r c y).log
    (fun z => (hJ z).ne')).differentiable (by simp)
  have h (j : Fin n) : HasFDerivAt (fun z : Positions n => L (z j))
      ((fderiv ℝ L (x j)).comp (ContinuousLinearMap.proj j)) x := by
    have hProj : HasFDerivAt (fun z : Positions n => z j) (ContinuousLinearMap.proj j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) j).hasFDerivAt
    exact (hL (x j)).hasFDerivAt.comp x hProj
  rw [log_fragmentTranslationJacobian_eq_sum r c y hJ, (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero]
  · simp

private theorem sqrt_eq_exp_half_log {a : ℝ} (ha : 0 < a) :
    Real.sqrt a = Real.exp ((1 / 2 : ℝ) * Real.log a) := by
  rw [show (1 / 2 : ℝ) * Real.log a = Real.log a / 2 by ring, ← Real.log_sqrt ha.le,
    Real.exp_log (Real.sqrt_pos.mpr ha)]

private theorem hasFDerivAt_sqrt_fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (x : Positions n) :
    HasFDerivAt (fun z : Positions n => Real.sqrt (fragmentTranslationJacobian r c y z))
      (((1 / 2 : ℝ) * Real.sqrt (fragmentTranslationJacobian r c y x)) •
        fderiv ℝ (fun z : Positions n => Real.log (fragmentTranslationJacobian r c y z)) x) x := by
  have hEq : (fun z : Positions n => Real.sqrt (fragmentTranslationJacobian r c y z)) =
      fun z => Real.exp ((1 / 2 : ℝ) * Real.log (fragmentTranslationJacobian r c y z)) :=
    funext fun z => sqrt_eq_exp_half_log (fragmentTranslationJacobian_pos r c y hJ z)
  have hLog := ((contDiff_log_fragmentTranslationJacobian r c y hJ).differentiable (by simp) x).hasFDerivAt
  rw [hEq, sqrt_eq_exp_half_log (fragmentTranslationJacobian_pos r c y hJ x)]
  simpa only [smul_eq_mul, smul_smul, mul_comm] using (hLog.const_smul (1 / 2 : ℝ)).exp

/-- The pullback derivative in one electronic coordinate, with the positive
half-log-Jacobian term for the laboratory-to-reference pullback. -/
theorem fderiv_fragmentTranslationSpinorPullback_apply_single (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ : Spinor n)
    (s : Spins n) (x : Positions n) (i : Fin n) (v : Spatial)
    (hψ : DifferentiableAt ℝ (ψ s) (fragmentTranslationPositions r c y x)) :
    fderiv ℝ (fragmentTranslationSpinorPullback r c y ψ s) x (Pi.single i v) =
      Real.sqrt (fragmentTranslationJacobian r c y x) •
        (fderiv ℝ (ψ s) (fragmentTranslationPositions r c y x)
            (Pi.single i (fderiv ℝ (fragmentTranslationMap r c y) (x i) v)) +
          ((1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z))
            (x i) v) • ψ s (fragmentTranslationPositions r c y x)) := by
  have hPos : DifferentiableAt ℝ (fragmentTranslationPositions r c y) x := by
    refine differentiableAt_pi.mpr fun j => ?_
    exact ((contDiff_fragmentTranslationMap r c y).differentiable (by simp) (x j)).comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) j).differentiableAt
  have hPull := ((hasFDerivAt_sqrt_fragmentTranslationJacobian r c y hJ x).fun_smul
    (hψ.hasFDerivAt.comp x hPos.hasFDerivAt)).fderiv
  change fderiv ℝ (fun z : Positions n => Real.sqrt (fragmentTranslationJacobian r c y z) •
    (ψ s ∘ fragmentTranslationPositions r c y) z) x (Pi.single i v) = _
  rw [hPull]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, fderiv_fragmentTranslationPositions_apply_single,
    fderiv_log_fragmentTranslationJacobian_apply_single r c y hJ, Function.comp_apply, smul_add, smul_smul]
  rw [mul_comm (1 / 2 : ℝ)]
  simp only [smul_eq_mul, mul_assoc]

/-- Control a spatial linear derivative by its three Cartesian components. -/
theorem spatial_linear_derivative_sq_le (T : Spatial →L[ℝ] ℂ) (w : Spatial) :
    ‖T w‖ ^ 2 ≤ ‖w‖ ^ 2 * ∑ k : Fin 3, ‖T (EuclideanSpace.single k 1)‖ ^ 2 := by
  have hw : ∑ k : Fin 3, w k • EuclideanSpace.single k 1 = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
  have hNorm : ‖T w‖ ≤ ∑ k : Fin 3, ‖w k‖ * ‖T (EuclideanSpace.single k 1)‖ := by
    nth_rw 1 [← hw]
    simp only [map_sum, map_smul]
    simpa only [norm_smul] using
      norm_sum_le Finset.univ (fun k : Fin 3 => w k • T (EuclideanSpace.single k 1))
  rw [EuclideanSpace.norm_sq_eq]
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hNorm).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 3 => ‖w k‖)
      (fun k => ‖T (EuclideanSpace.single k 1)‖))

private theorem hasCompactSupport_log_fragmentTranslationSingleJacobian (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) : HasCompactSupport (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) := by
  let K := ⋃ a : ι, closedBall (c a) (r / 4)
  have hK : IsCompact K := isCompact_iUnion fun a => isCompact_closedBall (c a) (r / 4)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hz
  by_contra hzK
  have hDist (a : ι) : r / 4 < dist z (c a) :=
    lt_of_not_ge fun h => hzK (mem_iUnion.mpr ⟨a, mem_closedBall.mpr h⟩)
  apply hz
  change Real.log (fragmentTranslationSingleJacobian r c y z) = 0
  rw [fragmentTranslationSingleJacobian, fderiv_fragmentTranslationMap_eq_outside r hr c y z hDist]
  change Real.log (LinearMap.det (LinearMap.id : Spatial →ₗ[ℝ] Spatial)) = 0
  rw [LinearMap.det_id, Real.log_one]

/-- The one-electron logarithmic Jacobian has a globally bounded derivative. -/
theorem exists_fderiv_log_fragmentTranslationSingleJacobian_bounded (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z,
      ‖fderiv ℝ (fun x => Real.log (fragmentTranslationSingleJacobian r c y x)) z‖ ≤ B := by
  let L (z : Spatial) := Real.log (fragmentTranslationSingleJacobian r c y z)
  have hL : ContDiff ℝ ∞ L := (contDiff_fragmentTranslationSingleJacobian r c y).log (fun z => (hJ z).ne')
  have hSupport : HasCompactSupport (fderiv ℝ L) :=
    (hasCompactSupport_log_fragmentTranslationSingleJacobian r hr c y).fderiv ℝ
  obtain ⟨B, hB⟩ := hSupport.exists_bound_of_continuous (hL.continuous_fderiv (by simp))
  exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩

/-- Each pulled-back electronic derivative is controlled by the Jacobian
density times the original mass and the three original directional energies.
The constant is independent of the wavefunction, spin, and electron position. -/
theorem exists_fragmentTranslationSpinorPullback_derivative_sq_bound (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (ψ : Spinor n) (s : Spins n) (x : Positions n) (i : Fin n) (j : Fin 3),
      DifferentiableAt ℝ (ψ s) (fragmentTranslationPositions r c y x) →
      ‖fderiv ℝ (fragmentTranslationSpinorPullback r c y ψ s) x (coordinateDirection i j)‖ ^ 2 ≤
        fragmentTranslationJacobian r c y x * C *
          (‖ψ s (fragmentTranslationPositions r c y x)‖ ^ 2 +
            ∑ k : Fin 3, ‖fderiv ℝ (ψ s) (fragmentTranslationPositions r c y x) (coordinateDirection i k)‖ ^ 2) := by
  obtain ⟨D, hD, hDerivative⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := ι)
  let A := D / r * (∑ a, ‖y a‖) + 1
  have hA (z : Spatial) : ‖fderiv ℝ (fragmentTranslationMap r c y) z‖ ≤ A := by
    let T := fderiv ℝ (fragmentTranslationMap r c y) z
    calc
      ‖T‖ = ‖T - ContinuousLinearMap.id ℝ Spatial + ContinuousLinearMap.id ℝ Spatial‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ A := add_le_add (hDerivative r hr c y z) ContinuousLinearMap.norm_id_le
  let L (z : Spatial) := Real.log (fragmentTranslationSingleJacobian r c y z)
  obtain ⟨B, _, hB⟩ := exists_fderiv_log_fragmentTranslationSingleJacobian_bounded r hr c y hJ
  let M := max (A ^ 2) ((B / 2) ^ 2)
  refine ⟨2 * M, mul_nonneg (by norm_num) ((sq_nonneg A).trans (le_max_left _ _)), ?_⟩
  intro n ψ s x i j hψ
  let P := fragmentTranslationPositions r c y x
  let T := (fderiv ℝ (ψ s) P).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
  let e := EuclideanSpace.single j (1 : ℝ)
  let w := fderiv ℝ (fragmentTranslationMap r c y) (x i) e
  let b := (1 / 2 : ℝ) * fderiv ℝ L (x i) e
  let S := ∑ k : Fin 3, ‖T (EuclideanSpace.single k 1)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ‖e‖ = 1 := by simp [e]
  have hw : ‖w‖ ≤ A := by
    calc
      _ ≤ ‖fderiv ℝ (fragmentTranslationMap r c y) (x i)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by rw [he, mul_one]; exact hA _
  have hb : ‖b‖ ≤ B / 2 := by
    have h := ((fderiv ℝ L (x i)).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hB (x i)) (norm_nonneg _))
    rw [he, mul_one] at h
    calc
      ‖b‖ = (1 / 2 : ℝ) * ‖fderiv ℝ L (x i) e‖ := by
        dsimp only [b]
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      _ ≤ (1 / 2 : ℝ) * B := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = B / 2 := by ring
  have hT : ‖T w‖ ^ 2 ≤ M * S := by
    exact (spatial_linear_derivative_sq_le T w).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_max_left _ _)) hS)
  have hB' : ‖b • ψ s P‖ ^ 2 ≤ M * ‖ψ s P‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (le_max_right _ _)) (sq_nonneg _)
  have hPlus : ‖T w + b • ψ s P‖ ^ 2 ≤ (2 * M) * (‖ψ s P‖ ^ 2 + S) := by
    have hTri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (T w) (b • ψ s P)) 2
    have hSquare := sq_nonneg (‖T w‖ - ‖b • ψ s P‖)
    nlinarith only [hTri, hSquare, hT, hB']
  have hPos : 0 < fragmentTranslationJacobian r c y x := fragmentTranslationJacobian_pos r c y hJ x
  change ‖fderiv ℝ (fragmentTranslationSpinorPullback r c y ψ s) x (Pi.single i e)‖ ^ 2 ≤
    fragmentTranslationJacobian r c y x * (2 * M) * (‖ψ s P‖ ^ 2 + S)
  rw [fderiv_fragmentTranslationSpinorPullback_apply_single r c y hJ ψ s x i e hψ]
  change ‖Real.sqrt (fragmentTranslationJacobian r c y x) • (T w + b • ψ s P)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hPos.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hPlus hPos.le

/-- The laboratory derivative of a transported state in one electronic direction.
Here `ψ` is the reference state and `φ` is its laboratory representative, so
the half-log-Jacobian term has the minus sign of the kinetic pullback. -/
theorem fderiv_fragmentTranslation_of_pullback_apply_single (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ φ : Spinor n)
    (hPullback : fragmentTranslationSpinorPullback r c y φ = ψ)
    (s : Spins n) (x : Positions n) (i : Fin n) (v : Spatial) (A : Spatial ≃L[ℝ] Spatial)
    (hA : (A : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) (x i))
    (hφ : DifferentiableAt ℝ (φ s) (fragmentTranslationPositions r c y x)) :
    fderiv ℝ (φ s) (fragmentTranslationPositions r c y x) (Pi.single i v) =
      (Real.sqrt (fragmentTranslationJacobian r c y x))⁻¹ •
        (fderiv ℝ (ψ s) x (Pi.single i (A.symm v)) -
          ((1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z))
            (x i) (A.symm v)) • ψ s x) := by
  let a := Real.sqrt (fragmentTranslationJacobian r c y x)
  let b := (1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) (x i) (A.symm v)
  let p := fragmentTranslationPositions r c y x
  let q := fderiv ℝ (φ s) p (Pi.single i v)
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr (fragmentTranslationJacobian_pos r c y hJ x)).ne'
  have hRight : fderiv ℝ (fragmentTranslationMap r c y) (x i) (A.symm v) = v := by
    rw [← hA]
    exact A.apply_symm_apply v
  have h := fderiv_fragmentTranslationSpinorPullback_apply_single r c y hJ φ s x i (A.symm v) hφ
  rw [hPullback, hRight] at h
  have hValue : a • φ s p = ψ s x := congrArg (fun f : Spinor n => f s x) hPullback
  change q = a⁻¹ • (fderiv ℝ (ψ s) x (Pi.single i (A.symm v)) - b • ψ s x)
  rw [← hValue, h, smul_add, smul_comm b a, add_sub_cancel_right, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

/-- The volume factor cancels the inverse square-root amplitude in the
transformed kinetic integrand, leaving the reference directional derivative
along the inverse Jacobian applied to the laboratory direction. -/
theorem jacobian_mul_norm_fderiv_fragmentTranslation_of_pullback_sq (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ φ : Spinor n)
    (hPullback : fragmentTranslationSpinorPullback r c y φ = ψ)
    (s : Spins n) (x : Positions n) (i : Fin n) (v : Spatial) (A : Spatial ≃L[ℝ] Spatial)
    (hA : (A : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) (x i))
    (hφ : DifferentiableAt ℝ (φ s) (fragmentTranslationPositions r c y x)) :
    fragmentTranslationJacobian r c y x *
      ‖fderiv ℝ (φ s) (fragmentTranslationPositions r c y x) (Pi.single i v)‖ ^ 2 =
        ‖fderiv ℝ (ψ s) x (Pi.single i (A.symm v)) -
          ((1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z))
            (x i) (A.symm v)) • ψ s x‖ ^ 2 := by
  rw [fderiv_fragmentTranslation_of_pullback_apply_single r c y hJ ψ φ hPullback s x i v A hA hφ,
    norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_pow, Real.sq_sqrt (fragmentTranslationJacobian_pos r c y hJ x).le, ← mul_assoc,
    mul_inv_cancel₀ (fragmentTranslationJacobian_pos r c y hJ x).ne', one_mul]

end Isomerization
