import Isomerization.FragmentTranslationInverseKineticBound

open Filter Function MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- One laboratory coordinate axis transformed to reference coordinates. -/
def fragmentTranslationInverseAxis (H : Spatial ≃ₜ Spatial) (z : Spatial) (j : Fin 3) : Spatial :=
  fderiv ℝ (H.symm : Spatial → Spatial) (H z) (EuclideanSpace.single j 1)

theorem continuous_fragmentTranslationInverseAxis (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (j : Fin 3) :
    Continuous (fun z => fragmentTranslationInverseAxis H z j) :=
  ((hSmooth.continuous_fderiv (by simp)).comp H.continuous).clm_apply continuous_const

theorem norm_fragmentTranslationInverseAxis_le (H : Spatial ≃ₜ Spatial)
    (hLip : LipschitzWith 2 H.symm) (z : Spatial) (j : Fin 3) :
    ‖fragmentTranslationInverseAxis H z j‖ ≤ 2 := by
  unfold fragmentTranslationInverseAxis
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [EuclideanSpace.norm_single, norm_one, mul_one]
  simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitz ℝ (x₀ := H z) hLip

/-- The mass coefficient subtracted from the weak directional derivative. -/
def fragmentTranslationLogCoefficient (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (z : Spatial) (j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z
    (fragmentTranslationInverseAxis H z j)

private theorem continuous_fragmentTranslationLogCoefficient (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (j : Fin 3) :
    Continuous (fun z => fragmentTranslationLogCoefficient r c y H z j) :=
  continuous_const.mul ((((contDiff_fragmentTranslationSingleJacobian r c y).log fun z =>
    (hJ z).ne').continuous_fderiv (by simp)).clm_apply (continuous_fragmentTranslationInverseAxis H hSmooth j))

private theorem norm_fragmentTranslationLogCoefficient_le (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hLip : LipschitzWith 2 H.symm) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (z : Spatial) (j : Fin 3) : ‖fragmentTranslationLogCoefficient r c y H z j‖ ≤ B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB z)
  have h := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z)
      (fragmentTranslationInverseAxis H z j)).trans
    (mul_le_mul (hB z) (norm_fragmentTranslationInverseAxis_le H hLip z j) (norm_nonneg _) hB₀)
  unfold fragmentTranslationLogCoefficient
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith only [h]

private def closedJetProjection (a : JetIndex n) : sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : JetIndex n => SpinorL2 n) a).comp
    (sobolevGraphClosure n).subtypeL

private theorem continuous_inverseAxis_coord (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (i : Fin n) (j k : Fin 3) :
    Continuous (fun x : Positions n => fragmentTranslationInverseAxis H (x i) j k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp
    ((continuous_fragmentTranslationInverseAxis H hSmooth j).comp (continuous_apply i))

private theorem norm_inverseAxis_coord_le (H : Spatial ≃ₜ Spatial) (hLip : LipschitzWith 2 H.symm)
    (i : Fin n) (j k : Fin 3) (x : Positions n) : ‖fragmentTranslationInverseAxis H (x i) j k‖ ≤ 2 :=
  (PiLp.norm_apply_le (fragmentTranslationInverseAxis H (x i) j) k).trans
    (norm_fragmentTranslationInverseAxis_le H hLip (x i) j)

/-- A Cartesian component of the lab gradient in reference coordinates,
formed directly from the closed weak derivatives and the reference state. -/
def fragmentTranslationClosedDerivative (r : ℝ) (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (s : Spins n) (i : Fin n) (j : Fin 3) : sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  (∑ k : Fin 3, (scalarMultiplierL2 (fun x => fragmentTranslationInverseAxis H (x i) j k)
    (continuous_inverseAxis_coord H hSmooth i j k) (norm_inverseAxis_coord_le H hLip i j k)).comp
      (closedJetProjection (s, some (i, k)))) -
    (scalarMultiplierL2 (fun x => fragmentTranslationLogCoefficient r c y H (x i) j)
      ((continuous_fragmentTranslationLogCoefficient r c y H hSmooth hJ j).comp (continuous_apply i))
      (fun x => norm_fragmentTranslationLogCoefficient_le r c y H hLip hB (x i) j)).comp
        (closedJetProjection (s, none))

private theorem spinorL2_sum_apply_ae {η : Type*} (t : Finset η) (v : η → SpinorL2 n) :
    ((∑ k ∈ t, v k : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] fun x => ∑ k ∈ t, v k x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume))
  | insert k t hkt ih =>
    rw [Finset.sum_insert hkt]
    filter_upwards [Lp.coeFn_add (v k) (∑ l ∈ t, v l), ih] with x hx hsum
    change (v k + ∑ l ∈ t, v l) x = _
    rw [hx, Pi.add_apply, hsum, Finset.sum_insert hkt]

theorem fragmentTranslationClosedDerivative_ae (r : ℝ) (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    (fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u : Positions n → ℂ)
      =ᵐ[volume] fun x =>
        (∑ k : Fin 3, fragmentTranslationInverseAxis H (x i) j k • u.val (s, some (i, k)) x) -
          fragmentTranslationLogCoefficient r c y H (x i) j • u.val (s, none) x := by
  let v (k : Fin 3) := scalarMultiplierL2 (fun x => fragmentTranslationInverseAxis H (x i) j k)
    (continuous_inverseAxis_coord H hSmooth i j k) (norm_inverseAxis_coord_le H hLip i j k)
      (u.val (s, some (i, k)))
  let w := scalarMultiplierL2 (fun x => fragmentTranslationLogCoefficient r c y H (x i) j)
    ((continuous_fragmentTranslationLogCoefficient r c y H hSmooth hJ j).comp (continuous_apply i))
    (fun x => norm_fragmentTranslationLogCoefficient_le r c y H hLip hB (x i) j) (u.val (s, none))
  have hv (k : Fin 3) : (v k : Positions n → ℂ) =ᵐ[volume] fun x =>
      fragmentTranslationInverseAxis H (x i) j k • u.val (s, some (i, k)) x :=
    scalarMultiplierL2_ae _ _ _ _
  have hw : (w : Positions n → ℂ) =ᵐ[volume] fun x =>
      fragmentTranslationLogCoefficient r c y H (x i) j • u.val (s, none) x :=
    scalarMultiplierL2_ae _ _ _ _
  simp only [fragmentTranslationClosedDerivative, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change ((∑ k, v k) - w : SpinorL2 n) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub (∑ k, v k) w, spinorL2_sum_apply_ae Finset.univ v,
    ae_all_iff.mpr hv, hw] with x hSub hSum hV hW
  rw [hSub, Pi.sub_apply, hSum, hW]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hV k

private theorem fderiv_along_electron_axis {f : Positions n → ℂ} (x : Positions n) (i : Fin n)
    (v : Spatial) : fderiv ℝ f x (Pi.single i v) =
      ∑ k : Fin 3, v k • fderiv ℝ f x (coordinateDirection i k) := by
  have h : ∑ k : Fin 3, v k • EuclideanSpace.single k 1 = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  let L := (fderiv ℝ f x).comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
  change L v = ∑ k, v k • L (EuclideanSpace.single k 1)
  conv_lhs => rw [← h, map_sum]
  simp only [map_smul]

theorem fragmentTranslationClosedDerivative_core_ae (r : ℝ) (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (ψ : FermionFormCore n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    (fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j (formCoreToClosure n ψ) :
      Positions n → ℂ) =ᵐ[volume] fun x =>
      fragmentTranslationCorrectedDerivative r c y ψ.val s x i (fragmentTranslationInverseAxis H (x i) j) := by
  filter_upwards [fragmentTranslationClosedDerivative_ae r c y H hSmooth hLip hJ hB
    (formCoreToClosure n ψ) s i j, formCoreGraph_massEntry ψ s,
    ae_all_iff.mpr (fun k => formCoreGraph_derivativeEntry ψ s i k)] with x hOut hMass hD
  rw [hOut]
  change (∑ k : Fin 3, fragmentTranslationInverseAxis H (x i) j k • formCoreGraph n ψ (s, some (i, k)) x) -
      fragmentTranslationLogCoefficient r c y H (x i) j • formCoreGraph n ψ (s, none) x = _
  rw [hMass, fragmentTranslationCorrectedDerivative, fderiv_along_electron_axis]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (hD k)

/-- The corrected closed derivative has a pointwise quadratic bound in
the original value and the three original weak derivatives. -/
theorem fragmentTranslationClosedDerivative_sq_le_ae (r : ℝ) (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ∀ᵐ x : Positions n ∂volume,
      ‖fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u x‖ ^ 2 ≤
        8 * (∑ k : Fin 3, ‖u.val (s, some (i, k)) x‖ ^ 2) + 2 * B ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
  filter_upwards [fragmentTranslationClosedDerivative_ae r c y H hSmooth hLip hJ hB u s i j] with x hx
  let W := fragmentTranslationInverseAxis H (x i) j
  let d (k : Fin 3) := u.val (s, some (i, k)) x
  let v := u.val (s, none) x
  let β := fragmentTranslationLogCoefficient r c y H (x i) j
  let D := ∑ k : Fin 3, ‖d k‖ ^ 2
  let p := ∑ k : Fin 3, W k • d k
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSum : ‖p‖ ≤ ∑ k : Fin 3, ‖W k‖ * ‖d k‖ := by
    simpa only [p, norm_smul] using norm_sum_le Finset.univ (fun k : Fin 3 => W k • d k)
  have hCS : ‖p‖ ^ 2 ≤ ‖W‖ ^ 2 * D := by
    rw [EuclideanSpace.norm_sq_eq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hSum 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖W k‖) (fun k => ‖d k‖))
  have hP : ‖p‖ ^ 2 ≤ 4 * D := hCS.trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_fragmentTranslationInverseAxis_le H hLip (x i) j) 2).trans_eq (by norm_num)) hD)
  have hMass : ‖β • v‖ ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (norm_fragmentTranslationLogCoefficient_le r c y H hLip hB (x i) j) 2) (sq_nonneg _)
  rw [hx]
  change ‖p - β • v‖ ^ 2 ≤ 8 * D + 2 * B ^ 2 * ‖v‖ ^ 2
  have hTri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p (β • v)) 2
  nlinarith only [hTri, sq_nonneg (‖p‖ - ‖β • v‖), hP, hMass]

end Isomerization
