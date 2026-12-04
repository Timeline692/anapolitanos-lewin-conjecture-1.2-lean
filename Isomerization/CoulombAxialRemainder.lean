import Isomerization.CoulombFarFieldPolynomial
import Isomerization.InverseSqrtTaylorDerivatives

open Filter
open scoped BigOperators Topology

noncomputable section

namespace Isomerization

private def normalizedInverseSqrt (z : ℝ) : ℝ := (Real.sqrt (1 + z))⁻¹

/-- The normalized Coulomb kernel remainder in axial variable `x` and
squared displacement `y`, after the first six homogeneous coefficients. -/
def coulombAxialRemainder (x y : ℝ) : ℝ :=
  normalizedInverseSqrt (2 * x + y) - inverseSqrtTaylor5 (2 * x + y) +
    coulombTaylorRecombinationDefect x y

theorem coulombAxialRemainder_eq (x y : ℝ) :
    coulombAxialRemainder x y = (Real.sqrt (1 + 2 * x + y))⁻¹ -
      ∑ k : Fin 6, coulombHomogeneousCoeff x y k := by
  unfold coulombAxialRemainder normalizedInverseSqrt coulombTaylorRecombinationDefect
  rw [add_assoc 1 (2 * x) y]
  ring

private theorem hasDerivAt_axialAffine (x y : ℝ) : HasDerivAt (fun t : ℝ => 2 * t + y) 2 x := by
  simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (2 : ℝ)).add_const y)

private theorem deriv_coulombAxialRemainder (x y : ℝ) (h : 0 < 1 + (2 * x + y)) :
    deriv (fun t => coulombAxialRemainder t y) x =
      2 * (deriv normalizedInverseSqrt (2 * x + y) - deriv inverseSqrtTaylor5 (2 * x + y)) +
        deriv (fun t => coulombTaylorRecombinationDefect t y) x := by
  have hf : DifferentiableAt ℝ normalizedInverseSqrt (2 * x + y) :=
    (inverseSqrt_hasDerivAt _ h).differentiableAt
  have hg := hf.hasDerivAt.sub (inverseSqrtTaylor5_hasDerivAt (2 * x + y)).differentiableAt.hasDerivAt
  have he := ((hg.comp x (hasDerivAt_axialAffine x y)).add
    (differentiable_coulombTaylorRecombinationDefect y x).hasDerivAt).deriv
  change deriv (fun t => coulombAxialRemainder t y) x = _ at he
  rw [he]
  ring

private theorem deriv2_coulombAxialRemainder (x y : ℝ) (h : 0 < 1 + (2 * x + y)) :
    deriv (deriv (fun t => coulombAxialRemainder t y)) x =
      4 * (deriv (deriv normalizedInverseSqrt) (2 * x + y) -
        deriv (deriv inverseSqrtTaylor5) (2 * x + y)) +
        deriv (deriv (fun t => coulombTaylorRecombinationDefect t y)) x := by
  have hpos : ∀ᶠ t in 𝓝 x, 0 < 1 + (2 * t + y) := by
    have hc : Continuous (fun t : ℝ => 1 + (2 * t + y)) :=
      continuous_const.add ((continuous_const.mul continuous_id).add continuous_const)
    exact (isOpen_lt continuous_const hc).mem_nhds h
  have hlocal : deriv (fun t => coulombAxialRemainder t y) =ᶠ[𝓝 x] fun t =>
      2 * (deriv normalizedInverseSqrt (2 * t + y) - deriv inverseSqrtTaylor5 (2 * t + y)) +
      deriv (fun s => coulombTaylorRecombinationDefect s y) t :=
    hpos.mono fun t ht => deriv_coulombAxialRemainder t y ht
  have hf : DifferentiableAt ℝ (deriv normalizedInverseSqrt) (2 * x + y) :=
    (inverseSqrt_hasDerivAt_deriv _ h).differentiableAt
  have hg := hf.hasDerivAt.sub (inverseSqrtTaylor5_hasDerivAt_deriv (2 * x + y)).differentiableAt.hasDerivAt
  have hchain := ((hg.comp x (hasDerivAt_axialAffine x y)).const_mul (2 : ℝ)).add
    (differentiable_deriv_coulombTaylorRecombinationDefect y x).hasDerivAt
  have hd := hchain.deriv
  change deriv (fun t =>
      2 * (deriv normalizedInverseSqrt (2 * t + y) - deriv inverseSqrtTaylor5 (2 * t + y)) +
      deriv (fun s => coulombTaylorRecombinationDefect s y) t) x = _ at hd
  rw [hlocal.deriv_eq, hd]
  ring

private theorem abs_two_mul_add_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₅ : ρ ≤ 1 / 5)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) : |2 * x + y| ≤ 1 / 2 ∧ |2 * x + y| ≤ 3 * ρ := by
  have hρ₁ : ρ ≤ 1 := hρ₅.trans (by norm_num)
  have hz : |2 * x + y| ≤ 2 * ρ + ρ ^ 2 := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact add_le_add (mul_le_mul_of_nonneg_left hx zero_le_two) hy)
  constructor
  · have hρ₂ := pow_le_pow_left₀ hρ hρ₅ 2
    linarith only [hz, hρ₅, hρ₂]
  · have hρ₂ := mul_le_mul_of_nonneg_left hρ₁ hρ
    linarith only [hz, hρ₂, pow_two ρ]

/-- The first axial derivative of the normalized remainder loses one
power of the displacement radius. -/
theorem abs_deriv_coulombAxialRemainder_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₅ : ρ ≤ 1 / 5)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) :
    |deriv (fun t => coulombAxialRemainder t y) x| ≤ 2264 * ρ ^ 5 := by
  obtain ⟨hz, hz'⟩ := abs_two_mul_add_le hρ hρ₅ hx hy
  have hpos : 0 < 1 + (2 * x + y) := by linarith only [(abs_le.mp hz).1]
  rw [deriv_coulombAxialRemainder x y hpos]
  have hExact := inverseSqrtTaylor5_deriv_error_le (2 * x + y) hz
  have hPoly := abs_coulombTaylor_recombination_deriv_le hρ (hρ₅.trans (by norm_num)) hx hy
  have hPower := pow_le_pow_left₀ (abs_nonneg _) hz' 5
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * (4 * (3 * ρ) ^ 5) + 320 * ρ ^ 5 := by
      rw [abs_mul, abs_of_nonneg zero_le_two]
      exact add_le_add (mul_le_mul_of_nonneg_left (hExact.trans
        (mul_le_mul_of_nonneg_left hPower (by norm_num : (0 : ℝ) ≤ 4))) zero_le_two) hPoly
    _ = _ := by ring

/-- The second axial derivative loses two powers of the displacement radius. -/
theorem abs_deriv2_coulombAxialRemainder_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₅ : ρ ≤ 1 / 5)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) :
    |deriv (deriv (fun t => coulombAxialRemainder t y)) x| ≤ 7760 * ρ ^ 4 := by
  obtain ⟨hz, hz'⟩ := abs_two_mul_add_le hρ hρ₅ hx hy
  have hpos : 0 < 1 + (2 * x + y) := by linarith only [(abs_le.mp hz).1]
  rw [deriv2_coulombAxialRemainder x y hpos]
  have hExact := inverseSqrtTaylor5_second_deriv_error_le (2 * x + y) hz
  have hPoly := abs_coulombTaylor_recombination_deriv2_le hρ (hρ₅.trans (by norm_num)) hx hy
  have hPower := pow_le_pow_left₀ (abs_nonneg _) hz' 4
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 4 * (20 * (3 * ρ) ^ 4) + 1280 * ρ ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hExact.trans
        (mul_le_mul_of_nonneg_left hPower (by norm_num : (0 : ℝ) ≤ 20))) (by norm_num)) hPoly
    _ = _ := by ring

end Isomerization
