import Isomerization.PhysicalMultiplierAveraging
import Isomerization.PhysicalOverlapApproximants
import Mathlib.Analysis.Normed.Operator.Mul

open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

private theorem norm_fderiv_affine_line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x v : X} {f : X → ℝ} (hf : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (fun t : ℝ => f (x + t • v)) 0‖ = ‖fderiv ℝ f x v‖ := by
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hLine : HasFDerivAt (fun t : ℝ => x + t • v) L 0 := L.hasFDerivAt.const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have h := (hf'.comp 0 hLine).fderiv
  change fderiv ℝ (fun t : ℝ => f (x + t • v)) 0 = (fderiv ℝ f x).comp L at h
  rw [h]
  exact ((ContinuousLinearMap.ring_lmap_equiv_self ℝ ℝ).norm_map
    ((fderiv ℝ f x).comp L)).symm.trans (by
      change ‖fderiv ℝ f x (L 1)‖ = _
      simp [L])

/-- Weighted directional derivative bound for the actual signed overlap
multiplier. The terms on the right use the same directional derivatives
as the physical graph coordinates. -/
theorem norm_fderiv_labelledRegularizedOverlapMultiplier_apply_weighted_le {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) {b d : Positions n → ℝ}
    {x v : Positions n} (hb : DifferentiableAt ℝ b x) (hd : Differentiable ℝ d)
    (hb₀ : 0 ≤ b x) (hd₀ : ∀ s ∈ T, 0 ≤ d (x - s)) (hdb : ∀ s ∈ T, d (x - s) ≤ b x)
    {ε : ℝ} (hε : 0 < ε) :
    b x * ‖fderiv ℝ (labelledRegularizedOverlapMultiplier T σ b d ε) x v‖ ≤
      ∑ s ∈ T, |σ s| * (2 * ‖fderiv ℝ d (x - s) v‖ + 2 * ‖fderiv ℝ b x v‖) := by
  let bLine (t : ℝ) := b (x + t • v)
  let dLine (s : Positions n) (t : ℝ) := d (x - s + t • v)
  have hLine (y : Positions n) : DifferentiableAt ℝ (fun t : ℝ => y + t • v) 0 :=
    ((differentiableAt_id.smul_const v).const_add y)
  have hbLine : DifferentiableAt ℝ bLine 0 :=
    (by simpa only [zero_smul, add_zero] using hb : DifferentiableAt ℝ b (x + (0 : ℝ) • v)).comp
      0 (hLine x)
  have hdLine (s : Positions n) : DifferentiableAt ℝ (dLine s) 0 :=
    (hd _).comp 0 (hLine (x - s))
  have hSum := norm_fderiv_finite_regularized_sq_ratio_weighted_le T σ hbLine
    (by simpa only [bLine, zero_smul, add_zero] using hb₀) (fun s _ => hdLine s)
    (fun s hs => by simpa only [dLine, zero_smul, add_zero] using hd₀ s hs)
    (fun s hs => by simpa only [bLine, dLine, zero_smul, add_zero] using hdb s hs) hε
  have hEq : (fun t : ℝ => ∑ s ∈ T, σ s * (dLine s t ^ 2 / (bLine t ^ 2 + ε))) =
      fun t : ℝ => labelledRegularizedOverlapMultiplier T σ b d ε (x + t • v) := by
    funext t
    simp only [bLine, dLine, labelledRegularizedOverlapMultiplier]
    congr 1
    ext s
    rw [add_sub_right_comm]
  have hDiff : DifferentiableAt ℝ (labelledRegularizedOverlapMultiplier T σ b d ε) x := by
    refine DifferentiableAt.fun_sum fun s _ => ?_
    have hdS := (hd (x - s)).comp x (differentiableAt_id.sub_const s)
    have hDen := (add_pos_of_nonneg_of_pos (sq_nonneg (b x)) hε).ne'
    have hInv : DifferentiableAt ℝ (fun y => (b y ^ 2 + ε)⁻¹) x :=
      (hasFDerivAt_inv hDen).differentiableAt.comp x ((hb.fun_pow 2).add_const ε)
    simpa only [div_eq_mul_inv] using ((hdS.fun_pow 2).fun_mul hInv).const_mul (σ s)
  rw [hEq, norm_fderiv_affine_line hDiff] at hSum
  simpa only [bLine, dLine, zero_smul, add_zero, norm_fderiv_affine_line hb,
    norm_fderiv_affine_line (hd _)] using hSum

/-- The cutoff amplitude's slope is controlled by the cutoff slope and
the directional derivatives of the actual spin components. -/
theorem norm_fderiv_cutoff_regularizedSpinAmplitude_le {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {ψ : Spinor n} (hψ : ∀ t, ContDiff ℝ ∞ (ψ t)) {θ : Positions n → ℝ}
    (hθ : Differentiable ℝ θ) (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (x v : Positions n) :
    ‖fderiv ℝ (fun y => θ y * regularizedSpinAmplitude δ ψ y) x v‖ ≤
      ‖fderiv ℝ θ x v‖ * (δ + ∑ t, ‖ψ t x‖) + ∑ t, ‖fderiv ℝ (ψ t) x v‖ := by
  let b := regularizedSpinAmplitude δ ψ
  have hb₀ : 0 ≤ b x := Real.sqrt_nonneg _
  have hb := (contDiff_regularizedSpinAmplitude hδ.ne' hψ).differentiable (by simp) x
  have hB : b x ≤ δ + ∑ t, ‖ψ t x‖ := by
    have hS : 0 ≤ ∑ t, ‖ψ t x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hSq := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun t => ‖ψ t x‖) (fun _ _ => norm_nonneg _)
    apply (sq_le_sq₀ hb₀ (add_nonneg hδ.le hS)).1
    change (√(δ ^ 2 + spinMassDensity ψ x)) ^ 2 ≤ _
    rw [spinMassDensity, Real.sq_sqrt (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    nlinarith [mul_nonneg hδ.le hS]
  have hD : ‖fderiv ℝ b x v‖ ≤ ∑ t, ‖fderiv ℝ (ψ t) x v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1
    exact (norm_fderiv_regularizedSpinAmplitude_sq_le hδ.ne' hψ x v).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))
  change ‖fderiv ℝ (fun y => θ y * b y) x v‖ ≤ _
  rw [((hθ x).hasFDerivAt.fun_mul hb.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_comm _ _))
  · rw [norm_mul, Real.norm_of_nonneg (hθ₀ x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ₁ x)).trans hD
  · rw [norm_mul, Real.norm_of_nonneg hb₀, mul_comm]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)

end Isomerization
