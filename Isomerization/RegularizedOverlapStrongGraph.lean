import Isomerization.PhysicalMultiplierAveraging
import Isomerization.RegularizedOverlapGradient
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section
namespace Isomerization

private theorem bounded_complex_mul_memLp {n : ℕ} (a : Positions n → ℂ)
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : ∀ᵐ x ∂volume, ‖a x‖ ≤ C)
    (v : SpinorL2 n) : MemLp (fun x => a x * v x) 2 volume := by
  refine (Lp.memLp v).of_le_mul (c := C) (ha.mul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [hC] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Uniformly bounded coefficients that converge almost everywhere preserve
strong L² convergence of a second, varying factor. -/
theorem exists_strong_L2_mul_of_bounded_ae {n : ℕ}
    (a : ℕ → Positions n → ℂ) (a₀ : Positions n → ℂ)
    (v : ℕ → SpinorL2 n) (v₀ : SpinorL2 n)
    (ha : ∀ k, AEStronglyMeasurable (a k) volume) (ha₀ : AEStronglyMeasurable a₀ volume)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ k, ∀ᵐ x ∂volume, ‖a k x‖ ≤ C)
    (hC_lim : ∀ᵐ x ∂volume, ‖a₀ x‖ ≤ C)
    (hPoint : ∀ᵐ x ∂volume, Tendsto (fun k => a k x) atTop (𝓝 (a₀ x)))
    (hStrong : Tendsto v atTop (𝓝 v₀)) :
    ∃ (w : ℕ → SpinorL2 n) (w₀ : SpinorL2 n), Tendsto w atTop (𝓝 w₀) ∧
      (∀ k, (w k : Positions n → ℂ) =ᵐ[volume] fun x => a k x * v k x) ∧
      ((w₀ : Positions n → ℂ) =ᵐ[volume] fun x => a₀ x * v₀ x) := by
  let P (k : ℕ) (u : SpinorL2 n) :=
    (bounded_complex_mul_memLp (a k) (ha k) (hC k) u).toLp (fun x => a k x * u x)
  let Q := (bounded_complex_mul_memLp a₀ ha₀ hC_lim v₀).toLp (fun x => a₀ x * v₀ x)
  have hP (k : ℕ) (u : SpinorL2 n) : (P k u : Positions n → ℂ) =ᵐ[volume] fun x => a k x * u x :=
    MemLp.coeFn_toLp _
  have hQ : (Q : Positions n → ℂ) =ᵐ[volume] fun x => a₀ x * v₀ x :=
    MemLp.coeFn_toLp _
  refine ⟨fun k => P k (v k), Q, ?_, fun k => hP k (v k), hQ⟩
  have hDynamicBound (k : ℕ) : ‖P k (v k) - P k v₀‖ ≤ C * ‖v k - v₀‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hP k (v k), hP k v₀, Lp.coeFn_sub (P k (v k)) (P k v₀), Lp.coeFn_sub (v k) v₀,
      hC k] with x h1 h2 h3 h4 hx
    rw [h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hDynamic : Tendsto (fun k => P k (v k) - P k v₀) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) hDynamicBound ?_
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_iff_norm_sub_tendsto_zero.1 hStrong)
  have hStatic : Tendsto (fun k => P k v₀) atTop (𝓝 Q) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have hEq (k : ℕ) : ‖P k v₀ - Q‖ ^ 2 = ∫ x, ‖(a k x - a₀ x) * v₀ x‖ ^ 2 := by
      rw [spinorL2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [hP k v₀, hQ, Lp.coeFn_sub (P k v₀) Q] with x h1 h2 h3
      rw [h3, Pi.sub_apply, h1, h2, sub_mul]
    have hInt : Tendsto (fun k => ∫ x, ‖(a k x - a₀ x) * v₀ x‖ ^ 2) atTop (𝓝 0) := by
      suffices h : Tendsto (fun k => ∫ x, ‖(a k x - a₀ x) * v₀ x‖ ^ 2)
          atTop (𝓝 (∫ _ : Positions n, (0 : ℝ))) by simpa only [integral_zero] using h
      refine tendsto_integral_of_dominated_convergence (fun x => (C + C) ^ 2 * ‖v₀ x‖ ^ 2)
        (fun k => (((ha k).sub ha₀).mul (Lp.aestronglyMeasurable v₀)).norm.pow 2)
        ((spinorL2_integrable_norm_sq v₀).const_mul _) ?_ ?_
      · intro k
        filter_upwards [hC k, hC_lim] with x h1 h2
        have hDiff : ‖a k x - a₀ x‖ ≤ C + C := (norm_sub_le _ _).trans (add_le_add h1 h2)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (add_nonneg hC₀ hC₀)).2 hDiff) (sq_nonneg _)
      · filter_upwards [hPoint] with x hx
        simpa only [sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (((hx.sub (tendsto_const_nhds (x := a₀ x))).mul (tendsto_const_nhds (x := v₀ x))).norm.pow 2)
    have hSq : Tendsto (fun k => ‖P k v₀ - Q‖ ^ 2) atTop (𝓝 0) :=
      hInt.congr (fun k => (hEq k).symm)
    have hRoot : Tendsto (fun k => √(‖P k v₀ - Q‖ ^ 2)) atTop (𝓝 (√0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hSq
    rw [Real.sqrt_zero] at hRoot
    exact hRoot.congr (fun _ => Real.sqrt_sq (norm_nonneg _))
  simpa only [sub_add_cancel, zero_add] using hDynamic.add hStatic

/-- Coefficients of the derivatives of the state, numerator amplitude, and
denominator amplitude in the exact regularized product rule. -/
def regularizedOverlapProductCoefficients (ε d b : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(d ^ 2 / (b ^ 2 + ε) : ℝ),
    (2 * d / (b ^ 2 + ε) : ℝ) * z,
    -((2 * b * d ^ 2 / (b ^ 2 + ε) ^ 2 : ℝ) * z)]

theorem norm_regularizedOverlapProductCoefficients_le {ε d b : ℝ} {z : ℂ}
    (hε : 0 < ε) (hd : 0 ≤ d) (hdb : d ≤ b) (hz : ‖z‖ ≤ b) (i : Fin 3) :
    ‖regularizedOverlapProductCoefficients ε d b z i‖ ≤ 2 := by
  have hb := hd.trans hdb
  let B := b ^ 2 + ε
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hSq : d ^ 2 ≤ b ^ 2 := (sq_le_sq₀ hd hb).2 hdb
  have hBsq : (b ^ 2) ^ 2 ≤ B ^ 2 :=
    (sq_le_sq₀ (sq_nonneg _) hB.le).2 (le_add_of_nonneg_right hε.le)
  fin_cases i
  · change ‖((d ^ 2 / B : ℝ) : ℂ)‖ ≤ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hB.le)]
    exact ((div_le_one hB).2 (hSq.trans (le_add_of_nonneg_right hε.le))).trans (by norm_num)
  · change ‖((2 * d / B : ℝ) : ℂ) * z‖ ≤ 2
    have hA : 0 ≤ 2 * d / B := div_nonneg (mul_nonneg (by norm_num) hd) hB.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left hz hA).trans ?_
    rw [mul_comm, ← mul_div_assoc]
    apply (div_le_iff₀ hB).2
    have h := mul_le_mul_of_nonneg_left hdb hb
    dsimp only [B]
    nlinarith only [h, hε.le]
  · change ‖-(((2 * b * d ^ 2 / B ^ 2 : ℝ) : ℂ) * z)‖ ≤ 2
    have hA : 0 ≤ 2 * b * d ^ 2 / B ^ 2 := by positivity
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left hz hA).trans ?_
    rw [mul_comm, ← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hB _)).2
    have h := mul_le_mul_of_nonneg_left hSq (sq_nonneg b)
    nlinarith only [h, hBsq]

theorem continuous_regularizedOverlapProductCoefficients {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ × ℂ => regularizedOverlapProductCoefficients ε p.1 p.2.1 p.2.2 i) := by
  have hB : Continuous (fun p : ℝ × ℝ × ℂ => p.2.1 ^ 2 + ε) :=
    (continuous_fst.comp continuous_snd).pow 2 |>.add continuous_const
  have hB₀ (p : ℝ × ℝ × ℂ) : p.2.1 ^ 2 + ε ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
  fin_cases i
  · exact Complex.continuous_ofReal.comp ((continuous_fst.pow 2).div hB hB₀)
  · exact (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).div hB hB₀)).mul (continuous_snd.comp continuous_snd)
  · exact ((Complex.continuous_ofReal.comp
      ((((continuous_const.mul (continuous_fst.comp continuous_snd)).mul (continuous_fst.pow 2))).div
        (hB.pow 2) (fun p => pow_ne_zero _ (hB₀ p)))).mul (continuous_snd.comp continuous_snd)).neg

private theorem fderiv_regularizedOverlapProduct_apply {n : ℕ}
    {b d : Positions n → ℝ} {u : Positions n → ℂ} {x : Positions n} (v : Positions n)
    (hb : DifferentiableAt ℝ b x) (hd : DifferentiableAt ℝ d x) (hu : DifferentiableAt ℝ u x)
    {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (fun y => ((d y ^ 2 / (b y ^ 2 + ε) : ℝ) : ℂ) * u y) x v =
      ∑ i : Fin 3, regularizedOverlapProductCoefficients ε (d x) (b x) (u x) i *
        ![fderiv ℝ u x v, (fderiv ℝ d x v : ℝ), (fderiv ℝ b x v : ℝ)] i := by
  have hDen : 0 < b x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hInv : DifferentiableAt ℝ (fun y => (b y ^ 2 + ε)⁻¹) x :=
    (hasFDerivAt_inv hDen.ne').differentiableAt.comp x ((hb.pow 2).add_const ε)
  have hQ : DifferentiableAt ℝ (fun y => d y ^ 2 / (b y ^ 2 + ε)) x := by
    simpa only [div_eq_mul_inv] using (hd.pow 2).fun_mul hInv
  have hD := (hQ.hasFDerivAt.fun_smul hu.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => (d y ^ 2 / (b y ^ 2 + ε)) • u y) x v = _
  rw [hD, fderiv_regularized_sq_ratio hb hd hε]
  simp only [Fin.sum_univ_three, regularizedOverlapProductCoefficients, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem spinorL2_finset_sum_ae {n : ℕ} {ι : Type*} (T : Finset ι) (f : ι → SpinorL2 n)
    {a : ι → Positions n → ℂ} (h : ∀ i ∈ T, (f i : Positions n → ℂ) =ᵐ[volume] a i) :
    ((∑ i ∈ T, f i : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume]
      fun x => ∑ i ∈ T, a i x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Positions n))))
  | insert i T hi ih =>
      rw [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ T, f j),
        h i (Finset.mem_insert_self _ _), ih (fun j hj => h j (Finset.mem_insert_of_mem hj))] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hi]

set_option maxHeartbeats 1800000 in
/-- Strong graph passage for the exact product of a state and the
regularized overlap quotient. The hypotheses concern the input values
and directional derivatives. The strong convergence of the three
output derivative terms follows from uniform coefficient bounds. -/
theorem exists_regularizedOverlapProduct_mem_closedDirectionalGraph {n : ℕ}
    (v : Positions n) {ε : ℝ} (hε : 0 < ε)
    (b d : ℕ → Positions n → ℝ) (z : ℕ → Positions n → ℂ)
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hz : ∀ k, ContDiff ℝ ∞ (z k)) (hzSupp : ∀ k, HasCompactSupport (z k))
    (b₀ d₀ : Positions n → ℝ) (hb₀ : AEStronglyMeasurable b₀ volume)
    (hd₀ : AEStronglyMeasurable d₀ volume)
    (y : ℕ → SpinorL2 n) (y₀ : SpinorL2 n)
    (hy : ∀ k, (y k : Positions n → ℂ) =ᵐ[volume] z k)
    (hyStrong : Tendsto y atTop (𝓝 y₀))
    (D : Fin 3 → ℕ → SpinorL2 n) (D₀ : Fin 3 → SpinorL2 n)
    (hD : ∀ i k, (D i k : Positions n → ℂ) =ᵐ[volume]
      fun x => ![fderiv ℝ (z k) x v, (fderiv ℝ (d k) x v : ℝ), (fderiv ℝ (b k) x v : ℝ)] i)
    (hDStrong : ∀ i, Tendsto (D i) atTop (𝓝 (D₀ i)))
    (hPoint : ∀ᵐ x ∂volume, Tendsto (fun k => (d k x, b k x, z k x)) atTop (𝓝 (d₀ x, b₀ x, y₀ x)))
    (hOrder : ∀ k x, 0 ≤ d k x ∧ d k x ≤ b k x ∧ ‖z k x‖ ≤ b k x) :
    ∃ w dw : SpinorL2 n,
      (w, dw) ∈ closure (directionalDerivativeGraph n v) ∧
      ((w : Positions n → ℂ) =ᵐ[volume] fun x => ((d₀ x ^ 2 / (b₀ x ^ 2 + ε) : ℝ) : ℂ) * y₀ x) ∧
      ((dw : Positions n → ℂ) =ᵐ[volume] fun x =>
        ∑ i, regularizedOverlapProductCoefficients ε (d₀ x) (b₀ x) (y₀ x) i * D₀ i x) := by
  let a (i : Fin 3) (k : ℕ) (x : Positions n) :=
    regularizedOverlapProductCoefficients ε (d k x) (b k x) (z k x) i
  let a₀ (i : Fin 3) (x : Positions n) :=
    regularizedOverlapProductCoefficients ε (d₀ x) (b₀ x) (y₀ x) i
  have hM (i : Fin 3) (k : ℕ) : AEStronglyMeasurable (a i k) volume :=
    ((continuous_regularizedOverlapProductCoefficients hε i).comp
      ((hd k).continuous.prodMk ((hb k).continuous.prodMk (hz k).continuous))).aestronglyMeasurable
  have hM₀ (i : Fin 3) : AEStronglyMeasurable (a₀ i) volume :=
    (continuous_regularizedOverlapProductCoefficients hε i).comp_aestronglyMeasurable
      (hd₀.prodMk (hb₀.prodMk (Lp.aestronglyMeasurable y₀)))
  have hC (i : Fin 3) (k : ℕ) (x : Positions n) : ‖a i k x‖ ≤ 2 :=
    norm_regularizedOverlapProductCoefficients_le hε (hOrder k x).1 (hOrder k x).2.1 (hOrder k x).2.2 i
  have hP (i : Fin 3) : ∀ᵐ x ∂volume, Tendsto (fun k => a i k x) atTop (𝓝 (a₀ i x)) :=
    hPoint.mono (fun _ hx => (continuous_regularizedOverlapProductCoefficients hε i).continuousAt.tendsto.comp hx)
  have hC₀ (i : Fin 3) : ∀ᵐ x ∂volume, ‖a₀ i x‖ ≤ 2 := (hP i).mono (fun x hx =>
    isClosed_Iic.mem_of_tendsto hx.norm (Eventually.of_forall (fun k => hC i k x)))
  obtain ⟨w, w₀, hw, hwMass, hwMass₀⟩ := exists_strong_L2_mul_of_bounded_ae (a 0) (a₀ 0) y y₀
    (hM 0) (hM₀ 0) (by norm_num) (fun k => Eventually.of_forall (hC 0 k)) (hC₀ 0) (hP 0) hyStrong
  choose dw dw₀ hdw hGrad hGrad₀ using (fun i =>
    exists_strong_L2_mul_of_bounded_ae (a i) (a₀ i) (D i) (D₀ i) (hM i) (hM₀ i)
      (by norm_num) (fun k => Eventually.of_forall (hC i k)) (hC₀ i) (hP i) (hDStrong i))
  have hPair (k : ℕ) : (w k, ∑ i, dw i k) ∈ directionalDerivativeGraph n v := by
    let f (x : Positions n) := ((d k x ^ 2 / (b k x ^ 2 + ε) : ℝ) : ℂ) * z k x
    have hDen (x : Positions n) : b k x ^ 2 + ε ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
    have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp
      (((hd k).pow 2).div (((hb k).pow 2).add contDiff_const) hDen)).mul (hz k)
    have hfSupp : HasCompactSupport f := (hzSupp k).mul_left
    refine ⟨f, hf, hfSupp, Prod.ext ?_ ?_⟩
    · apply Lp.ext
      filter_upwards [hwMass k, hy k,
        (hf.continuous.memLp_of_hasCompactSupport hfSupp).coeFn_toLp] with x hx hyx hTo
      rw [hx, hyx, hTo]
      rfl
    · apply Lp.ext
      have hsum := spinorL2_finset_sum_ae Finset.univ (fun i => dw i k)
        (fun i _ => (hGrad i k).trans ((hD i k).mono (fun x hx => congrArg (a i k x * ·) hx)))
      filter_upwards [hsum,
        (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hfSupp.fderiv_apply ℝ v)).coeFn_toLp] with x hx hTo
      rw [hx, hTo]
      exact (fderiv_regularizedOverlapProduct_apply v ((hb k).differentiable (by simp) x)
        ((hd k).differentiable (by simp) x) ((hz k).differentiable (by simp) x) hε).symm
  have hGradLim : Tendsto (fun k : ℕ => ∑ i : Fin 3, dw i k) atTop (𝓝 (∑ i, dw₀ i)) :=
    tendsto_finset_sum Finset.univ (fun i _ => hdw i)
  have hPairLim : Tendsto (fun k : ℕ => (w k, ∑ i : Fin 3, dw i k)) atTop (𝓝 (w₀, ∑ i, dw₀ i)) :=
    by rw [nhds_prod_eq]; exact hw.prodMk hGradLim
  refine ⟨w₀, ∑ i, dw₀ i, ?_, hwMass₀, ?_⟩
  · exact isClosed_closure.mem_of_tendsto hPairLim (Eventually.of_forall (fun k => subset_closure (hPair k)))
  · exact spinorL2_finset_sum_ae Finset.univ dw₀ (fun i _ => hGrad₀ i)

end Isomerization
