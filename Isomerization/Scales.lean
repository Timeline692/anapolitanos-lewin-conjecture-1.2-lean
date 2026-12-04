import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Isomerization

open scoped BigOperators

/-- Spectators at scale s^24 contribute less than the near-pair margin at scale s. -/
theorem spectator_error_lt_margin
    {C a s : ℝ} (ha : 0 < a) (hs : 1 ≤ s) (hlarge : C / a < s) :
    C / s ^ 24 < a / s ^ 6 := by
  have hp : 0 < s := by linarith
  have hs18 : s ≤ s ^ 18 := by
    calc
      s = s ^ 1 := by ring
      _ ≤ s ^ 18 := pow_le_pow_right₀ hs (by decide)
  have hmul : C < a * s ^ 18 := by
    have hc : C < s * a := (div_lt_iff₀ ha).mp hlarge
    linarith [mul_le_mul_of_nonneg_left hs18 ha.le]
  calc
    C / s ^ 24 < (a * s ^ 18) / s ^ 24 :=
      div_lt_div_of_pos_right hmul (by positivity)
    _ = a / s ^ 6 := by
      rw [show (24 : ℕ) = 18 + 6 by decide, pow_add]
      field_simp

/-- A charged incoming fragment retains a strict net attraction in the
presence of the neutral fragment on the opposite ray. -/
theorem charged_incoming_margin
    {C u d : ℝ} (hC : 0 ≤ C) (hu : 0 < u) (hd : 0 ≤ d)
    (hscale : 4 * C ≤ u) :
    -1 / u + C / u ^ 2 + C / (u + d) ^ 2 ≤ -1 / (2 * u) := by
  have hud : 0 < u + d := by linarith
  have hp : u ^ 2 ≤ (u + d) ^ 2 := by nlinarith
  have h₁ : C / (u + d) ^ 2 ≤ C / u ^ 2 :=
    div_le_div_of_nonneg_left hC (by positivity) hp
  have h₂ : 2 * C / u ^ 2 ≤ 1 / (2 * u) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hscale) hu.le]
  have h₃ : 1 / (2 * u) + 1 / (2 * u) = 1 / u := by
    field_simp
    ring
  have h₄ : 2 * C / u ^ 2 = C / u ^ 2 + C / u ^ 2 := by ring
  rw [h₄] at h₂
  simp only [neg_div]
  linarith only [h₁, h₂, h₃]

/-- Opposite-ray interpolation about a point of maximal absolute charge. -/
theorem opposite_ray_margin
    {Q A B h r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hQB : B ≤ Q)
    (hr : 0 < r) (hrh : r < h) :
    -(Q * A) / r - Q * B / (h - r) + A * B / h ≤ -(Q * B) / h := by
  have hh : 0 < h := hr.trans hrh
  have hhsub : 0 < h - r := sub_pos.mpr hrh
  have hQ : 0 ≤ Q := hB.trans hQB
  have hfirst : A * B / h ≤ Q * A / r := by
    calc
      A * B / h ≤ Q * A / h := div_le_div_of_nonneg_right
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hQB hA) hh.le
      _ ≤ Q * A / r := div_le_div_of_nonneg_left (mul_nonneg hQ hA) hr hrh.le
  have hsecond : Q * B / h ≤ Q * B / (h - r) :=
    div_le_div_of_nonneg_left (mul_nonneg hQ hB) hhsub (by linarith)
  rw [neg_div, neg_div]
  linarith

/-- The radial derivative bound used in the dispersion estimate. The
normalized radial direction is a unit vector of scalar coefficients. -/
theorem radial_norm_sq_le {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → ℝ) (deriv : ι → V) (he : (∑ i, e i ^ 2) = 1) :
    ‖∑ i, e i • deriv i‖ ^ 2 ≤ ∑ i, ‖deriv i‖ ^ 2 := by
  have hn : ‖∑ i, e i • deriv i‖ ≤ ∑ i, |e i| * ‖deriv i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs] using
      (norm_sum_le Finset.univ (fun i => e i • deriv i))
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |e i|) (fun i => ‖deriv i‖)
  rw [show (∑ i, |e i| ^ 2) = 1 by simpa only [sq_abs] using he, one_mul] at hsq
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hsq

end Isomerization
