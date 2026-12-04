import Isomerization.NeutralPointChargeSector
import Isomerization.CoulombExteriorPoleAverage

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The potential involving one charge, with all other charge positions frozen. -/
def pointChargeRow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (i : ι) (y : Spatial) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset ι).erase i, q i * q j * invDistance y (x j)

private theorem pointChargeEnergy_eq_row_add_frozen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (i : ι) :
    pointChargeEnergy q x = pointChargeRow q x i (x i) +
      (∑ a ∈ (Finset.univ : Finset ι).erase i,
        ∑ b ∈ (Finset.univ : Finset ι).erase i,
          q a * q b / dist (x a) (x b)) / 2 := by
  let E (a b : ι) := q a * q b / dist (x a) (x b)
  let A := (Finset.univ : Finset ι).erase i
  have hErase (a : ι) : (∑ b, E a b) = (∑ b ∈ A, E a b) + E a i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hSym (a : ι) : E a i = E i a := by
    change q a * q i / dist (x a) (x i) = q i * q a / dist (x i) (x a)
    rw [mul_comm, dist_comm]
  have hRow : pointChargeRow q x i (x i) = ∑ b ∈ A, E i b := by
    simp only [pointChargeRow, E, A, invDistance, div_eq_mul_inv]
  have hSelf : E i i = 0 := by simp [E]
  have hAll : (∑ a, ∑ b, E a b) = (∑ a ∈ A, ∑ b, E a b) + (∑ b, E i b) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  unfold pointChargeEnergy
  rw [Fintype.sum_prod_type]
  change (∑ a, ∑ b, E a b) / 2 =
    pointChargeRow q x i (x i) + (∑ a ∈ A, ∑ b ∈ A, E a b) / 2
  rw [hAll, hErase i, hSelf, add_zero, hRow]
  conv_lhs =>
    arg 1
    arg 1
    enter [2, a]
    rw [hErase a, hSym a]
  rw [Finset.sum_add_distrib]
  ring

/-- Moving one label changes the full energy by exactly the change in
the potential of that label. -/
theorem pointChargeEnergy_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (i : ι) (y : Spatial) :
    pointChargeEnergy q (Function.update x i y) =
      pointChargeEnergy q x + (pointChargeRow q x i y - pointChargeRow q x i (x i)) := by
  have hRow : pointChargeRow q (Function.update x i y) i ((Function.update x i y) i) =
      pointChargeRow q x i y := by
    rw [Function.update_self]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [pointChargeEnergy_eq_row_add_frozen q (Function.update x i y) i, hRow,
    pointChargeEnergy_eq_row_add_frozen q x i]
  have hFrozen : (∑ a ∈ (Finset.univ : Finset ι).erase i,
        ∑ b ∈ (Finset.univ : Finset ι).erase i,
          q a * q b / dist ((Function.update x i y) a) ((Function.update x i y) b)) =
      ∑ a ∈ (Finset.univ : Finset ι).erase i,
        ∑ b ∈ (Finset.univ : Finset ι).erase i, q a * q b / dist (x a) (x b) := by
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ha),
      Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [hFrozen]
  ring

/-- The negative full Coulomb sum contains a strictly negative row. -/
theorem exists_neg_pointChargeRow_of_pointChargeEnergy_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (x : ι → Spatial)
    (hE : pointChargeEnergy q x < 0) : ∃ i, pointChargeRow q x i (x i) < 0 := by
  by_contra! h
  have hTotal : 2 * pointChargeEnergy q x = ∑ i, pointChargeRow q x i (x i) := by
    unfold pointChargeEnergy
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    let E (j : ι) := q i * q j / dist (x i) (x j)
    change (∑ j, E j) = pointChargeRow q x i (x i)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [pointChargeRow, E, div_eq_mul_inv, invDistance]
  have hNN := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) (fun i _ => h i)
  linarith only [hE, hNN, hTotal]

/-- A zero-charge label has no contribution to a moving label's row. -/
theorem pointChargeRow_eq_nonzero_poles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (i : ι) (y : Spatial) [DecidablePred (fun j => q j ≠ 0)] :
    pointChargeRow q x i y =
      ∑ j : {j // j ≠ i ∧ q j ≠ 0}, q i * q j * invDistance y (x j) := by
  let A := (Finset.univ : Finset ι).erase i
  have hFilter : pointChargeRow q x i y =
      ∑ j ∈ A.filter (fun j => q j ≠ 0), q i * q j * invDistance y (x j) := by
    unfold pointChargeRow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : q j = 0 <;> simp [hj]
  rw [hFilter]
  exact Finset.sum_subtype (A.filter (fun j => q j ≠ 0))
    (fun j => by simp [A]) (fun j => q i * q j * invDistance y (x j))

end Isomerization
