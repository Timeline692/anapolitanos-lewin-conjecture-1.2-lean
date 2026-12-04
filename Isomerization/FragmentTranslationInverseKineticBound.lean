import Isomerization.FragmentTranslationKineticEnergy

open Function
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem inverse_fragmentTranslationDifferential_eq (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hInvSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z) (z : Spatial) :
    ((A z).symm : Spatial →L[ℝ] Spatial) = fderiv ℝ (H.symm : Spatial → Spatial) (H z) := by
  have hF : HasFDerivAt (H : Spatial → Spatial) (A z : Spatial →L[ℝ] Spatial) z := by
    rw [hMap, hA]
    exact ((contDiff_fragmentTranslationMap r c y).differentiable (by simp) z).hasFDerivAt
  have hInv : DifferentiableAt ℝ (H.symm : Spatial → Spatial) (H z) :=
    hInvSmooth.differentiable (by simp) _
  have hChain := (hInv.hasFDerivAt.comp z hF).fderiv
  have hId : ((H.symm : Spatial → Spatial) ∘ H) = id := funext H.symm_apply_apply
  rw [hId, (hasFDerivAt_id z).fderiv] at hChain
  ext1 w
  have h := congrArg (fun T : Spatial →L[ℝ] Spatial => T ((A z).symm w)) hChain
  simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

theorem norm_inverse_fragmentTranslationDifferential_le (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hInvSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) {K : NNReal}
    (hInvLip : LipschitzWith K H.symm)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z) (z : Spatial) :
    ‖((A z).symm : Spatial →L[ℝ] Spatial)‖ ≤ (K : ℝ) := by
  rw [inverse_fragmentTranslationDifferential_eq r c y H hMap hInvSmooth A hA z]
  exact norm_fderiv_le_of_lipschitz ℝ hInvLip

/-- A bound on the inverse one-electron differential yields an upper bound
on the kinetic density with its Jacobian correction. -/
theorem exists_fragmentTranslationCorrectedDerivative_sq_bound (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (A : Spatial → Spatial ≃L[ℝ] Spatial) {K : ℝ} (_hK : 0 ≤ K)
    (hInv : ∀ z, ‖((A z).symm : Spatial →L[ℝ] Spatial)‖ ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (φ : Spinor n) (s : Spins n) (x : Positions n) (i : Fin n) (j : Fin 3),
      ‖fragmentTranslationCorrectedDerivative r c y φ s x i
        ((A (x i)).symm (EuclideanSpace.single j 1))‖ ^ 2 ≤
        C * (‖φ s x‖ ^ 2 + ∑ k : Fin 3, ‖fderiv ℝ (φ s) x (coordinateDirection i k)‖ ^ 2) := by
  obtain ⟨B, hBpos, hB⟩ := exists_fderiv_log_fragmentTranslationSingleJacobian_bounded r hr c y hJ
  let M := max (K ^ 2) ((B * K / 2) ^ 2)
  refine ⟨2 * M, mul_nonneg (by norm_num) ((sq_nonneg K).trans (le_max_left _ _)), ?_⟩
  intro n φ s x i j
  let e := EuclideanSpace.single j (1 : ℝ)
  let w := (A (x i)).symm e
  let L := fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) (x i)
  let T := (fderiv ℝ (φ s) x).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
  let S := ∑ k : Fin 3, ‖T (EuclideanSpace.single k 1)‖ ^ 2
  have he : ‖e‖ = 1 := by simp [e]
  have hw : ‖w‖ ≤ K := by
    calc
      _ ≤ ‖((A (x i)).symm : Spatial →L[ℝ] Spatial)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K := by rw [he, mul_one]; exact hInv _
  have hL : ‖L w‖ ≤ B * K :=
    (L.le_opNorm w).trans (mul_le_mul (hB (x i)) hw (norm_nonneg _) hBpos)
  have hLog := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hScaled : ‖(1 / 2 : ℝ) * L w‖ ≤ B * K / 2 := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [hLog]
  have hT : ‖T w‖ ^ 2 ≤ M * S :=
    (spatial_linear_derivative_sq_le T w).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) hw 2).trans (le_max_left _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hCorr : ‖((1 / 2 : ℝ) * L w) • φ s x‖ ^ 2 ≤ M * ‖φ s x‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hScaled 2).trans
      (le_max_right _ _)) (sq_nonneg _)
  change ‖T w - ((1 / 2 : ℝ) * L w) • φ s x‖ ^ 2 ≤ 2 * M * (‖φ s x‖ ^ 2 + S)
  have hTri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (T w) (((1 / 2 : ℝ) * L w) • φ s x)) 2
  have hSquare := sq_nonneg (‖T w‖ - ‖((1 / 2 : ℝ) * L w) • φ s x‖)
  nlinarith only [hTri, hSquare, hT, hCorr]

end Isomerization
