import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow

open scoped BigOperators

noncomputable section
namespace Isomerization

/-- The Fréchet derivative of the exact regularized weight appearing in the
finite-translate test multiplier. -/
theorem fderiv_regularized_sq_ratio {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b d : X → ℝ} {x : X} (hb : DifferentiableAt ℝ b x) (hd : DifferentiableAt ℝ d x)
    {ε : ℝ} (hε : 0 < ε) :
    fderiv ℝ (fun y => d y ^ 2 / (b y ^ 2 + ε)) x =
      (2 * d x / (b x ^ 2 + ε)) • fderiv ℝ d x -
        (2 * b x * d x ^ 2 / (b x ^ 2 + ε) ^ 2) • fderiv ℝ b x := by
  have hDen : 0 < b x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hDb : HasFDerivAt (fun y => b y ^ 2 + ε) ((2 * b x) • fderiv ℝ b x) x := by
    simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using (hb.hasFDerivAt.pow 2).add_const ε
  have hDd : HasFDerivAt (fun y => d y ^ 2) ((2 * d x) • fderiv ℝ d x) x := by
    simpa only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat] using hd.hasFDerivAt.pow 2
  have hInv : HasFDerivAt (fun y => (b y ^ 2 + ε)⁻¹)
      (-(2 * b x / (b x ^ 2 + ε) ^ 2) • fderiv ℝ b x) x := by
    refine ((hasFDerivAt_inv hDen.ne').comp x hDb).congr_fderiv ?_
    ext y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [show (fun y => d y ^ 2 / (b y ^ 2 + ε)) = (fun y => d y ^ 2 * (b y ^ 2 + ε)⁻¹) from
    funext fun _ => div_eq_mul_inv _ _, (hDd.fun_mul hInv).fderiv]
  ext y
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The weighted gradient of the regularized ratio is bounded uniformly in
the positive regularization parameter. Only the order at the evaluation
point and differentiability there are required. -/
theorem norm_fderiv_regularized_sq_ratio_weighted_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b d : X → ℝ} {x : X} (hb : DifferentiableAt ℝ b x) (hd : DifferentiableAt ℝ d x)
    (hd₀ : 0 ≤ d x) (hdb : d x ≤ b x) {ε : ℝ} (hε : 0 < ε) :
    b x * ‖fderiv ℝ (fun y => d y ^ 2 / (b y ^ 2 + ε)) x‖ ≤
      2 * ‖fderiv ℝ d x‖ + 2 * ‖fderiv ℝ b x‖ := by
  let B := b x ^ 2 + ε
  have hb₀ := hd₀.trans hdb
  have hB : 0 < B := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hA₀ : 0 ≤ 2 * d x / B := div_nonneg (mul_nonneg (by norm_num) hd₀) hB.le
  have hC₀ : 0 ≤ 2 * b x * d x ^ 2 / B ^ 2 := by positivity
  have hA : b x * (2 * d x / B) ≤ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hB).2
    have h := mul_le_mul_of_nonneg_left hdb hb₀
    dsimp only [B]
    nlinarith only [h, hε.le]
  have hC : b x * (2 * b x * d x ^ 2 / B ^ 2) ≤ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (pow_pos hB _)).2
    have h1 : d x ^ 2 ≤ b x ^ 2 := (sq_le_sq₀ hd₀ hb₀).2 hdb
    have h2 : (b x ^ 2) * (d x ^ 2) ≤ (b x ^ 2) * (b x ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have h3 : (b x ^ 2) ^ 2 ≤ B ^ 2 :=
      (sq_le_sq₀ (sq_nonneg _) hB.le).2 (le_add_of_nonneg_right hε.le)
    nlinarith only [h2, h3]
  rw [fderiv_regularized_sq_ratio hb hd hε]
  change b x * ‖(2 * d x / B) • fderiv ℝ d x -
    (2 * b x * d x ^ 2 / B ^ 2) • fderiv ℝ b x‖ ≤ _
  calc
    _ ≤ b x * (‖(2 * d x / B) • fderiv ℝ d x‖ +
        ‖(2 * b x * d x ^ 2 / B ^ 2) • fderiv ℝ b x‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hb₀
    _ = (b x * (2 * d x / B)) * ‖fderiv ℝ d x‖ +
        (b x * (2 * b x * d x ^ 2 / B ^ 2)) * ‖fderiv ℝ b x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hA₀, Real.norm_of_nonneg hC₀]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- For a finite signed sum the weighted gradients add with the absolute
values of the coefficients. -/
theorem norm_fderiv_finite_regularized_sq_ratio_weighted_le {X ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (T : Finset ι) (σ : ι → ℝ)
    {b : X → ℝ} {d : ι → X → ℝ} {x : X}
    (hb : DifferentiableAt ℝ b x) (hb₀ : 0 ≤ b x)
    (hd : ∀ i ∈ T, DifferentiableAt ℝ (d i) x) (hd₀ : ∀ i ∈ T, 0 ≤ d i x)
    (hdb : ∀ i ∈ T, d i x ≤ b x) {ε : ℝ} (hε : 0 < ε) :
    b x * ‖fderiv ℝ (fun y => ∑ i ∈ T, σ i * (d i y ^ 2 / (b y ^ 2 + ε))) x‖ ≤
      ∑ i ∈ T, |σ i| * (2 * ‖fderiv ℝ (d i) x‖ + 2 * ‖fderiv ℝ b x‖) := by
  let q (i : ι) (y : X) := d i y ^ 2 / (b y ^ 2 + ε)
  have hDen : 0 < b x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
  have hInv : DifferentiableAt ℝ (fun y => (b y ^ 2 + ε)⁻¹) x :=
    (hasFDerivAt_inv hDen.ne').differentiableAt.comp x ((hb.pow 2).add_const ε)
  have hq (i : ι) (hi : i ∈ T) : DifferentiableAt ℝ (q i) x := by
    simpa only [q, div_eq_mul_inv] using ((hd i hi).pow 2).fun_mul hInv
  change b x * ‖fderiv ℝ (fun y => ∑ i ∈ T, σ i * q i y) x‖ ≤ _
  rw [fderiv_fun_sum (fun i hi => (hq i hi).const_mul (σ i))]
  calc
    _ ≤ b x * (∑ i ∈ T, ‖fderiv ℝ (fun y => σ i * q i y) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hb₀
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [fderiv_const_mul (hq i hi), norm_smul, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (norm_fderiv_regularized_sq_ratio_weighted_le hb (hd i hi) (hd₀ i hi) (hdb i hi) hε)
        (abs_nonneg _)

end Isomerization
