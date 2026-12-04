import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The signed cross sum of two finite charge lists against a pair kernel. -/
def chargeCrossSum (q : ι → ℝ) (r : κ → ℝ) (K : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, q i * r j * K i j

/-- The dipole of a finite signed charge list in a chosen coordinate frame. -/
def chargeDipole (q : ι → ℝ) (x : ι → V) : V := ∑ i, q i • x i

/-- The single-list quadratic moment contributing to the monopole--quadrupole term. -/
def chargeQuadraticMoment (q : ι → ℝ) (x : ι → V) (e : V) : ℝ :=
  ∑ i, q i * ((3 * ⟪e, x i⟫_ℝ ^ 2 - ‖x i‖ ^ 2) / 2)

/-- The dipole--dipole interaction coefficient at the given direction. -/
def dipoleDipoleCoefficient (e D₁ D₂ : V) : ℝ :=
  ⟪D₁, D₂⟫_ℝ - 3 * ⟪e, D₁⟫_ℝ * ⟪e, D₂⟫_ℝ

private theorem chargeCrossSum_separable (q : ι → ℝ) (r : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    chargeCrossSum q r (fun i j => f i * g j) = (∑ i, q i * f i) * ∑ j, r j * g j := by
  unfold chargeCrossSum
  calc
    _ = ∑ i, ∑ j, (q i * f i) * (r j * g j) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    _ = _ := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]

/-- A kernel depending only on the left charge list factors through the right total charge. -/
theorem chargeCrossSum_left (q : ι → ℝ) (r : κ → ℝ) (f : ι → ℝ) :
    chargeCrossSum q r (fun i _ => f i) = (∑ i, q i * f i) * ∑ j, r j := by
  simpa only [mul_one] using chargeCrossSum_separable q r f (fun _ => 1)

/-- A kernel depending only on the right charge list factors through the left total charge. -/
theorem chargeCrossSum_right (q : ι → ℝ) (r : κ → ℝ) (f : κ → ℝ) :
    chargeCrossSum q r (fun _ j => f j) = (∑ i, q i) * ∑ j, r j * f j := by
  simpa only [one_mul, mul_one] using chargeCrossSum_separable q r (fun _ => 1) f

/-- Signed charge pairing is additive in the kernel. -/
theorem chargeCrossSum_add (q : ι → ℝ) (r : κ → ℝ) (K L : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => K i j + L i j) = chargeCrossSum q r K + chargeCrossSum q r L := by
  simp only [chargeCrossSum, mul_add, Finset.sum_add_distrib]

private theorem chargeCrossSum_sub (q : ι → ℝ) (r : κ → ℝ) (K L : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => K i j - L i j) = chargeCrossSum q r K - chargeCrossSum q r L := by
  simp only [chargeCrossSum, mul_sub, Finset.sum_sub_distrib]

private theorem chargeCrossSum_const_mul (q : ι → ℝ) (r : κ → ℝ) (c : ℝ) (K : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => c * K i j) = c * chargeCrossSum q r K := by
  simp only [chargeCrossSum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem chargeDipole_inner (q : ι → ℝ) (x : ι → V) (e : V) :
    ⟪e, chargeDipole q x⟫_ℝ = ∑ i, q i * ⟪e, x i⟫_ℝ := by
  simp only [chargeDipole, inner_sum, real_inner_smul_right]

/-- The inner-product kernel pairs the signed dipole sums. -/
theorem chargeCrossSum_inner (q : ι → ℝ) (r : κ → ℝ) (x : ι → V) (y : κ → V) :
    chargeCrossSum q r (fun i j => ⟪x i, y j⟫_ℝ) = ⟪chargeDipole q x, chargeDipole r y⟫_ℝ := by
  simp only [chargeCrossSum, chargeDipole, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ =>
    mul_left_comm (q i) (r j) ⟪x i, y j⟫_ℝ))

/-- The constant kernel coefficient is the product of the total signed charges. -/
theorem chargeCrossSum_monopole (q : ι → ℝ) (r : κ → ℝ) :
    chargeCrossSum q r (fun _ _ => 1) = (∑ i, q i) * ∑ j, r j := by
  simpa only [mul_one] using chargeCrossSum_left q r (fun _ => 1)

/-- The coefficient linear in the internal displacements couples charge to dipole. -/
theorem chargeCrossSum_linear (q : ι → ℝ) (r : κ → ℝ) (x : ι → V) (y : κ → V) (e : V) :
    chargeCrossSum q r (fun i j => -⟪e, y j - x i⟫_ℝ) =
      (∑ j, r j) * ⟪e, chargeDipole q x⟫_ℝ - (∑ i, q i) * ⟪e, chargeDipole r y⟫_ℝ := by
  simp_rw [inner_sub_right, neg_sub]
  rw [chargeCrossSum_sub, chargeCrossSum_left, chargeCrossSum_right, chargeDipole_inner, chargeDipole_inner]
  ring

private theorem pair_kernel_quadratic_expand (e x y : V) :
    (3 * ⟪e, y - x⟫_ℝ ^ 2 - ‖y - x‖ ^ 2) / 2 =
      ((3 * ⟪e, x⟫_ℝ ^ 2 - ‖x‖ ^ 2) / 2 + (3 * ⟪e, y⟫_ℝ ^ 2 - ‖y‖ ^ 2) / 2) +
        (⟪x, y⟫_ℝ - 3 * (⟪e, x⟫_ℝ * ⟪e, y⟫_ℝ)) := by
  rw [inner_sub_right, norm_sub_sq_real, real_inner_comm y x]
  ring

/-- The quadratic coefficient is the dipole--dipole term plus the two
monopole--quadrupole terms. -/
theorem chargeCrossSum_quadratic (q : ι → ℝ) (r : κ → ℝ) (x : ι → V) (y : κ → V) (e : V) :
    chargeCrossSum q r (fun i j => (3 * ⟪e, y j - x i⟫_ℝ ^ 2 - ‖y j - x i‖ ^ 2) / 2) =
      (∑ j, r j) * chargeQuadraticMoment q x e + (∑ i, q i) * chargeQuadraticMoment r y e +
        dipoleDipoleCoefficient e (chargeDipole q x) (chargeDipole r y) := by
  simp_rw [pair_kernel_quadratic_expand]
  rw [chargeCrossSum_add, chargeCrossSum_add, chargeCrossSum_left, chargeCrossSum_right, chargeCrossSum_sub,
    chargeCrossSum_const_mul, chargeCrossSum_inner, chargeCrossSum_separable]
  simp only [chargeQuadraticMoment, dipoleDipoleCoefficient, chargeDipole_inner]
  ring

/-- Two neutral finite charge lists have zero constant and linear terms.
The complete quadratic term is their dipole--dipole coefficient. -/
theorem neutral_chargeCrossSum_leading (q : ι → ℝ) (r : κ → ℝ) (x : ι → V) (y : κ → V) (e : V)
    (hq : (∑ i, q i) = 0) (hr : (∑ j, r j) = 0) :
    chargeCrossSum q r (fun _ _ => 1) = 0 ∧
      chargeCrossSum q r (fun i j => -⟪e, y j - x i⟫_ℝ) = 0 ∧
      chargeCrossSum q r (fun i j => (3 * ⟪e, y j - x i⟫_ℝ ^ 2 - ‖y j - x i‖ ^ 2) / 2) =
        dipoleDipoleCoefficient e (chargeDipole q x) (chargeDipole r y) := by
  simp only [chargeCrossSum_monopole, chargeCrossSum_linear, chargeCrossSum_quadratic, hq, hr,
    zero_mul, zero_sub, neg_zero, zero_add, and_self]

/-- A certified pairwise remainder enters the charge cross sum weighted by
the absolute products of the charges. -/
theorem abs_chargeCrossSum_le_of_bound (q : ι → ℝ) (r : κ → ℝ) (K b : ι → κ → ℝ) (A : ℝ)
    (h : ∀ i j, |K i j| ≤ A * b i j) :
    |chargeCrossSum q r K| ≤ A * ∑ i, ∑ j, |q i * r j| * b i j := by
  unfold chargeCrossSum
  calc
    _ ≤ ∑ i, |∑ j, q i * r j * K i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |q i * r j * K i j| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, A * (|q i * r j| * b i j) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      rw [abs_mul, mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)
    _ = _ := by simp only [Finset.mul_sum]

omit [InnerProductSpace ℝ V] in
/-- A sixth-moment inverse-seventh-order kernel bound yields the corresponding
absolute charge-weighted bound for the complete cross sum. -/
theorem abs_chargeCrossSum_remainder_sixth_le (q : ι → ℝ) (r : κ → ℝ) (x : ι → V) (y : κ → V)
    (K : ι → κ → ℝ) (C R : ℝ)
    (h : ∀ i j, |K i j| ≤ C * (1 + ‖y j - x i‖) ^ 6 / R ^ 7) :
    |chargeCrossSum q r K| ≤ (C / R ^ 7) * ∑ i, ∑ j, |q i * r j| * (1 + ‖y j - x i‖) ^ 6 := by
  apply abs_chargeCrossSum_le_of_bound q r K (fun i j => (1 + ‖y j - x i‖) ^ 6) (C / R ^ 7)
  intro i j
  calc
    |K i j| ≤ C * (1 + ‖y j - x i‖) ^ 6 / R ^ 7 := h i j
    _ = (C / R ^ 7) * (1 + ‖y j - x i‖) ^ 6 := by
      simp only [div_eq_mul_inv]
      ring

end Isomerization
