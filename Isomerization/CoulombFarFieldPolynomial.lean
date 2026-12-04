import Isomerization.Coulomb
import Isomerization.InverseSqrtTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

/-- Homogeneous coefficients for the inverse-distance expansion. The first
argument is an axial component and the second is a squared radius. -/
def coulombHomogeneousCoeff (a b : ℝ) : Fin 6 → ℝ :=
  ![1, -a, (3 * a ^ 2 - b) / 2, (3 * a * b - 5 * a ^ 3) / 2,
    (35 * a ^ 4 - 30 * a ^ 2 * b + 3 * b ^ 2) / 8,
    (-63 * a ^ 5 + 70 * a ^ 3 * b - 15 * a * b ^ 2) / 8]

def coulombMultipoleCoeff (e w : Spatial) (k : Fin 6) : ℝ :=
  coulombHomogeneousCoeff ⟪e, w⟫_ℝ (‖w‖ ^ 2) k

/-- The six terms of the Coulomb multipole expansion, from order one
through order six in the inverse separation. -/
def coulombFarFieldTaylor (r : ℝ) (e w : Spatial) : ℝ :=
  ∑ k : Fin 6, coulombMultipoleCoeff e w k / r ^ (k.val + 1)

theorem coulombMultipoleCoeff_zero (e w : Spatial) : coulombMultipoleCoeff e w 0 = 1 := rfl

theorem coulombMultipoleCoeff_one (e w : Spatial) : coulombMultipoleCoeff e w 1 = -⟪e, w⟫_ℝ := rfl

theorem coulombMultipoleCoeff_two (e w : Spatial) :
    coulombMultipoleCoeff e w 2 = (3 * ⟪e, w⟫_ℝ ^ 2 - ‖w‖ ^ 2) / 2 := rfl

theorem mul_coulombFarFieldTaylor_eq (r : ℝ) (hr : r ≠ 0) (e w : Spatial) :
    r * coulombFarFieldTaylor r e w =
      ∑ k : Fin 6, coulombHomogeneousCoeff (⟪e, w⟫_ℝ / r) (‖w‖ ^ 2 / r ^ 2) k := by
  rw [coulombFarFieldTaylor, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  fin_cases k <;> simp [coulombMultipoleCoeff, coulombHomogeneousCoeff] <;> field_simp

private def coulombDiscardedMonomials : Fin 9 → ℝ × (ℕ × ℕ) :=
  ![(-5 / 16, 0, 3), (35 / 128 * 24, 2, 2), (35 / 128 * 8, 1, 3), (35 / 128, 0, 4),
    (-63 / 256 * 80, 4, 1), (-63 / 256 * 80, 3, 2), (-63 / 256 * 40, 2, 3),
    (-63 / 256 * 10, 1, 4), (-63 / 256, 0, 5)]

private theorem abs_scaled_monomial_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) (i j k : ℕ) (hij : k ≤ i + 2 * j) :
    |x ^ i * y ^ j| ≤ ρ ^ k := by
  rw [abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ ρ ^ i * (ρ ^ 2) ^ j := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hx _)
      (pow_le_pow_left₀ (abs_nonneg y) hy _) (pow_nonneg (abs_nonneg y) _) (pow_nonneg hρ _)
    _ = ρ ^ (i + 2 * j) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_of_le_one hρ hρ' hij

private theorem abs_weighted_monomial_sum_le {α : Type*} [Fintype α]
    {x y ρ C : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2)
    (c : α → ℝ) (i j : α → ℕ) (k : ℕ) (hdeg : ∀ a, k ≤ i a + 2 * j a)
    (hC : (∑ a, |c a|) ≤ C) :
    |∑ a, c a * (x ^ i a * y ^ j a)| ≤ C * ρ ^ k := by
  calc
    _ ≤ ∑ a, |c a * (x ^ i a * y ^ j a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |c a| * ρ ^ k := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_scaled_monomial_le hρ hρ' hx hy _ _ _ (hdeg a)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hC (pow_nonneg hρ _)

/-- The polynomial terms discarded when regrouping the scalar expansion by
degree in the original displacement. -/
def coulombTaylorRecombinationDefect (x y : ℝ) : ℝ :=
  inverseSqrtTaylor5 (2 * x + y) - ∑ k : Fin 6, coulombHomogeneousCoeff x y k

private theorem coulombTaylorRecombinationDefect_eq (x y : ℝ) :
    coulombTaylorRecombinationDefect x y = ∑ j : Fin 9,
      (coulombDiscardedMonomials j).1 * (x ^ (coulombDiscardedMonomials j).2.1 * y ^ (coulombDiscardedMonomials j).2.2) := by
  norm_num [coulombTaylorRecombinationDefect, inverseSqrtTaylor5, Fin.sum_univ_succ,
    coulombDiscardedMonomials, coulombHomogeneousCoeff]
  ring

private theorem coulombDiscardedMonomials_degree (j : Fin 9) :
    6 ≤ (coulombDiscardedMonomials j).2.1 + 2 * (coulombDiscardedMonomials j).2.2 := by
  fin_cases j <;> decide

private theorem abs_coulombDiscardedMonomials_coeff_sum :
    (∑ j : Fin 9, |(coulombDiscardedMonomials j).1|) ≤ 64 := by
  norm_num [Fin.sum_univ_succ, coulombDiscardedMonomials]

/-- Substituting `2*x+y` in the scalar Taylor polynomial leaves only
monomials of weighted degree at least six after removing the six
homogeneous Coulomb coefficients. -/
theorem abs_coulombTaylor_recombination_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) :
    |inverseSqrtTaylor5 (2 * x + y) - (∑ k : Fin 6, coulombHomogeneousCoeff x y k)| ≤ 64 * ρ ^ 6 := by
  change |coulombTaylorRecombinationDefect x y| ≤ _
  rw [coulombTaylorRecombinationDefect_eq]
  exact abs_weighted_monomial_sum_le hρ hρ' hx hy _ _ _ 6
    coulombDiscardedMonomials_degree abs_coulombDiscardedMonomials_coeff_sum

private def coulombDiscardedAxialDerivCoeff (j : Fin 9) : ℝ :=
  (coulombDiscardedMonomials j).1 * (coulombDiscardedMonomials j).2.1

private theorem hasDerivAt_coulombTaylorRecombinationDefect (x y : ℝ) :
    HasDerivAt (fun t => coulombTaylorRecombinationDefect t y) (∑ j : Fin 9,
      coulombDiscardedAxialDerivCoeff j *
        (x ^ ((coulombDiscardedMonomials j).2.1 - 1) * y ^ (coulombDiscardedMonomials j).2.2)) x := by
  simp_rw [coulombTaylorRecombinationDefect_eq]
  apply HasDerivAt.fun_sum
  intro j _
  let q := coulombDiscardedMonomials j
  have h := ((((hasDerivAt_id x).pow q.2.1).mul_const (y ^ q.2.2))).const_mul q.1
  simpa only [coulombDiscardedAxialDerivCoeff, q, id_eq, mul_one, mul_assoc] using h

private theorem deriv_coulombTaylorRecombinationDefect (x y : ℝ) :
    deriv (fun t => coulombTaylorRecombinationDefect t y) x = ∑ j : Fin 9,
      coulombDiscardedAxialDerivCoeff j *
        (x ^ ((coulombDiscardedMonomials j).2.1 - 1) * y ^ (coulombDiscardedMonomials j).2.2) :=
  (hasDerivAt_coulombTaylorRecombinationDefect x y).deriv

private def coulombDiscardedAxialSecondDerivCoeff (j : Fin 9) : ℝ :=
  coulombDiscardedAxialDerivCoeff j * ((coulombDiscardedMonomials j).2.1 - 1 : ℕ)

private theorem hasDerivAt_deriv_coulombTaylorRecombinationDefect (x y : ℝ) :
    HasDerivAt (deriv (fun t => coulombTaylorRecombinationDefect t y)) (∑ j : Fin 9,
      coulombDiscardedAxialSecondDerivCoeff j *
        (x ^ (((coulombDiscardedMonomials j).2.1 - 1) - 1) * y ^ (coulombDiscardedMonomials j).2.2)) x := by
  rw [funext fun t => deriv_coulombTaylorRecombinationDefect t y]
  apply HasDerivAt.fun_sum
  intro j _
  let q := coulombDiscardedMonomials j
  have h := ((((hasDerivAt_id x).pow (q.2.1 - 1)).mul_const (y ^ q.2.2))).const_mul
    (coulombDiscardedAxialDerivCoeff j)
  simpa only [coulombDiscardedAxialSecondDerivCoeff, q, id_eq, mul_one, mul_assoc] using h

theorem differentiable_coulombTaylorRecombinationDefect (y : ℝ) :
    Differentiable ℝ (fun t => coulombTaylorRecombinationDefect t y) :=
  fun t => (hasDerivAt_coulombTaylorRecombinationDefect t y).differentiableAt

theorem differentiable_deriv_coulombTaylorRecombinationDefect (y : ℝ) :
    Differentiable ℝ (deriv (fun t => coulombTaylorRecombinationDefect t y)) :=
  fun t => (hasDerivAt_deriv_coulombTaylorRecombinationDefect t y).differentiableAt

theorem abs_coulombTaylor_recombination_deriv_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) :
    |deriv (fun t => coulombTaylorRecombinationDefect t y) x| ≤ 320 * ρ ^ 5 := by
  rw [deriv_coulombTaylorRecombinationDefect]
  apply abs_weighted_monomial_sum_le hρ hρ' hx hy
  · intro j
    have h := coulombDiscardedMonomials_degree j
    omega
  · norm_num [Fin.sum_univ_succ, coulombDiscardedAxialDerivCoeff, coulombDiscardedMonomials]

theorem abs_coulombTaylor_recombination_deriv2_le {x y ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hx : |x| ≤ ρ) (hy : |y| ≤ ρ ^ 2) :
    |deriv (deriv (fun t => coulombTaylorRecombinationDefect t y)) x| ≤ 1280 * ρ ^ 4 := by
  rw [(hasDerivAt_deriv_coulombTaylorRecombinationDefect x y).deriv]
  apply abs_weighted_monomial_sum_le hρ hρ' hx hy
  · intro j
    have h := coulombDiscardedMonomials_degree j
    omega
  · norm_num [Fin.sum_univ_succ, coulombDiscardedAxialSecondDerivCoeff,
      coulombDiscardedAxialDerivCoeff, coulombDiscardedMonomials]

end Isomerization
