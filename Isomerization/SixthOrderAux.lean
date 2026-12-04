import Isomerization.OccupationSchurScales
import Isomerization.AssignmentGroundMomentTranslation

open scoped InnerProductSpace
open MeasureTheory

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### Converting cutoff tails from exponential to sixth order

The low block and the source terms are bounded by exponentially small cutoff
tails. To assemble the sixth order Schur estimate the tails have to be measured
as `O(r⁻⁶)` on the physical scale, exactly as
`scaledCutoff_kineticResidual_le_inv_fourth` does at fourth order. -/

/-- Exponential decay beats any inverse power: the sixth-order form used to
replace the cutoff tails by polynomial decay. -/
theorem exp_neg_le_inv_sixth {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Real.exp (-(a * R)) ≤ 720 / (a * R) ^ 6 := by
  have haR : 0 < a * R := mul_pos ha hR
  have hpow : (0 : ℝ) < (a * R) ^ 6 := pow_pos haR 6
  have h := Real.pow_div_factorial_le_exp (a * R) haR.le 6
  rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (720 / (a * R) ^ 6)⁻¹ = (a * R) ^ 6 / 720 := by field_simp
    _ ≤ Real.exp (a * R) := h

/-- The sixth-order lift of `scaledCutoff_kineticResidual_le_inv_fourth`: an
exponentially small cutoff tail measured on a radius that grows at least
proportionally with the physical distance is `O(r⁻⁶)`, uniformly. -/
theorem scaledCutoff_expTail_le_inv_sixth
    {a M r R τ : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hr : 0 < r) (hτ : 0 < τ) (hscale : τ * r ≤ R) :
    M * Real.exp (-a * R) ≤ (720 * M / (a ^ 6 * τ ^ 6)) * r⁻¹ ^ 6 := by
  have hR : 0 < R := (mul_pos hτ hr).trans_le hscale
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hPow : (τ * r) ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ hτr.le hscale 6
  have ha6 : (0 : ℝ) < a ^ 6 := pow_pos ha 6
  have hExp : Real.exp (-a * R) ≤ 720 / (a * R) ^ 6 := by
    rw [neg_mul]; exact exp_neg_le_inv_sixth ha hR
  calc M * Real.exp (-a * R)
      ≤ M * (720 / (a * R) ^ 6) := mul_le_mul_of_nonneg_left hExp hM
    _ = 720 * M / (a ^ 6 * R ^ 6) := by field_simp
    _ ≤ 720 * M / (a ^ 6 * (τ * r) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hPow ha6.le)
    _ = (720 * M / (a ^ 6 * τ ^ 6)) * r⁻¹ ^ 6 := by
      rw [mul_pow, inv_pow]
      field_simp

/-! ### Norm control from the physical sixth moment

`assignmentPhysicalSixthMoment` contains the mass term `B ^ 6 * ‖u‖ ^ 2`, so a
uniform sixth-moment bound at radius one already bounds the ambient norm of the
reference vector. This removes the need for a separate vector-valued estimate
of `assignmentGroundProductSum`. -/

/-- The physical sixth moment is monotone in the radius parameter once that
parameter stays below one; the integral part does not depend on it. -/
theorem assignmentPhysicalSixthMoment_le_self_of_le_one
    (hn : 0 < n) (c : Bool → Spatial) (u : FermionAmbientL2 n)
    {B : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    assignmentPhysicalSixthMoment hn c B u ≤ assignmentPhysicalSixthMoment hn c 1 u := by
  unfold assignmentPhysicalSixthMoment
  have hpow : B ^ 6 ≤ 1 := pow_le_one₀ hB0 hB1
  have hterm : B ^ 6 * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  linarith only [hterm]

/-- A uniform bound on the sixth moment at unit radius already controls the
ambient norm of the reference vector. -/
theorem norm_le_of_sqrt_assignmentPhysicalSixthMoment_le
    (hn : 0 < n) (c : Bool → Spatial) (u : FermionAmbientL2 n)
    {N : ℝ} (hN : Real.sqrt (assignmentPhysicalSixthMoment hn c 1 u) ≤ N) :
    ‖u‖ ≤ N := by
  have hnonneg : (0 : ℝ) ≤ ∑ s : Spins n,
      ∫ x, farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2 := by
    apply Finset.sum_nonneg
    intro s _
    exact integral_nonneg fun x =>
      mul_nonneg (pow_nonneg (farthestClusterDistance_nonneg c x hn) 6) (sq_nonneg _)
  have hmass : ‖u‖ ^ 2 ≤ assignmentPhysicalSixthMoment hn c 1 u := by
    unfold assignmentPhysicalSixthMoment
    rw [one_pow, one_mul]
    linarith only [hnonneg]
  rw [← Real.sqrt_sq (norm_nonneg u)]
  exact (Real.sqrt_le_sqrt hmass).trans hN

/-- Combining the two: a unit-radius sixth-moment bound gives both the norm
bound and the bound the dipole bridge asks for, uniformly in the centre and in
every radius parameter below one. -/
theorem norm_and_sqrt_sixthMoment_le_of_unit
    (hn : 0 < n) (c : Bool → Spatial) (u : FermionAmbientL2 n)
    {B N : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hN : Real.sqrt (assignmentPhysicalSixthMoment hn c 1 u) ≤ N) :
    ‖u‖ ≤ N ∧ Real.sqrt (assignmentPhysicalSixthMoment hn c B u) ≤ N :=
  ⟨norm_le_of_sqrt_assignmentPhysicalSixthMoment_le hn c u hN,
    (Real.sqrt_le_sqrt (assignmentPhysicalSixthMoment_le_self_of_le_one hn c u hB0 hB1)).trans hN⟩

end Isomerization
