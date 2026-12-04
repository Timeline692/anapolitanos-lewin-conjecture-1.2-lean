import Isomerization.PotentialControl

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Multiplication by a real spatial localization function, common to all spins. -/
def localizeSpinor (χ : Positions n → ℝ) (ψ : Spinor n) : Spinor n :=
  fun s x => χ x • ψ s x

theorem localizeSpinor_smooth {χ : Positions n → ℝ} {ψ : Spinor n}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    ∀ s, ContDiff ℝ ∞ (localizeSpinor χ ψ s) ∧ HasCompactSupport (localizeSpinor χ ψ s) := by
  intro s
  refine ⟨hχ.smul (hψ s).1, (hψ s).2.mono ?_⟩
  intro x hx hzero
  apply hx
  change χ x • ψ s x = 0
  rw [hzero, smul_zero]

private theorem norm_real_smul_sq (c : ℝ) (u : ℂ) : ‖c • u‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem localizeSpinor_norm_sq_sum (χ : ι → Positions n → ℝ)
    (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1) (ψ : Spinor n) (s : Spins n) (x : Positions n) :
    ∑ a, ‖localizeSpinor (χ a) ψ s x‖ ^ 2 = ‖ψ s x‖ ^ 2 := by
  simp only [localizeSpinor, norm_real_smul_sq, ← Finset.sum_mul, hpart, one_mul]

private theorem quadraticPartition_derivative (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, Differentiable ℝ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (x v : Positions n) : ∑ a, χ a x * fderiv ℝ (χ a) x v = 0 := by
  have hd : HasFDerivAt (fun y => ∑ a, χ a y ^ 2)
      (∑ a, (2 • χ a x ^ (2 - 1)) • fderiv ℝ (χ a) x) x :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => ((hχ a x).hasFDerivAt).pow 2
  have hfun : (fun y => ∑ a, χ a y ^ 2) = fun _ : Positions n => (1 : ℝ) := funext hpart
  have hz := congrArg (fun D : Positions n →L[ℝ] ℝ => D v) hd.fderiv
  rw [hfun, fderiv_const_apply] at hz
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_assoc, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)

/-- Pointwise kinetic IMS identity in one direction of electronic configuration space. -/
theorem localizeSpinor_directional_ims (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, Differentiable ℝ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (s : Spins n) (hψ : Differentiable ℝ (ψ s)) (x v : Positions n) :
    ∑ a, ‖fderiv ℝ (localizeSpinor (χ a) ψ s) x v‖ ^ 2 =
      ‖fderiv ℝ (ψ s) x v‖ ^ 2 +
        (∑ a, (fderiv ℝ (χ a) x v) ^ 2) * ‖ψ s x‖ ^ 2 := by
  let g := fderiv ℝ (ψ s) x v
  let c (a : ι) := fderiv ℝ (χ a) x v
  have hzero : ∑ a, χ a x * c a = 0 := quadraticPartition_derivative χ hχ hpart x v
  calc
    _ = ∑ a, (χ a x ^ 2 * ‖g‖ ^ 2 + c a ^ 2 * ‖ψ s x‖ ^ 2 +
        (2 * inner ℝ g (ψ s x)) * (χ a x * c a)) := by
      apply Finset.sum_congr rfl
      intro a _
      have hD := ((hχ a x).hasFDerivAt.fun_smul (hψ x).hasFDerivAt).fderiv
      change ‖fderiv ℝ (fun y => χ a y • ψ s y) x v‖ ^ 2 = _
      rw [hD, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, norm_add_sq_real, norm_real_smul_sq,
        norm_real_smul_sq, real_inner_smul_left, real_inner_smul_right]
      dsimp only [g, c]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hpart, hzero, one_mul, mul_zero, add_zero, g, c]

end Isomerization
