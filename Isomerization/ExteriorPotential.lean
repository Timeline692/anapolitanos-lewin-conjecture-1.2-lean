import Isomerization.PotentialControl
import Isomerization.ClusterSlicing

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Electronic Coulomb potential restricted to a set of electron labels. -/
def restrictedElectronicPotential (m : Molecule) (Y : Configuration m)
    (inside : Finset (Fin n)) (x : Positions n) : ℝ :=
  (∑ i ∈ inside, ∑ j ∈ inside, if i < j then invDistance (x i) (x j) else 0) -
    ∑ i ∈ inside, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)

/-- If all nuclei are within radius `B` and exterior electrons are outside
radius `R`, dropping the exterior repulsions costs at most the exterior
nuclear-attraction bound. -/
theorem fragmentElectronicPotential_ge_restricted (m : Molecule) (Y : Configuration m)
    (inside : Finset (Fin n)) (x : Positions n) {B R : ℝ} (hBR : B < R)
    (hY : ∀ a, ‖Y.val a‖ ≤ B) (hX : ∀ i ∉ inside, R ≤ ‖x i‖) :
    restrictedElectronicPotential m Y inside x -
        (insideᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤
      fragmentElectronicPotential m Y x := by
  let P (i j : Fin n) := if i < j then invDistance (x i) (x j) else 0
  let A (i : Fin n) := ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)
  have hP (i j : Fin n) : 0 ≤ P i j := by
    unfold P
    split_ifs
    · exact inv_nonneg.mpr dist_nonneg
    · exact le_rfl
  have hp : (∑ i ∈ inside, ∑ j ∈ inside, P i j) ≤ ∑ i, ∑ j, P i j := by
    calc
      _ ≤ ∑ i ∈ inside, ∑ j, P i j := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hP i j
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => hP i j
  have ha : ∑ i ∈ insideᶜ, A i ≤
      (insideᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) := by
    calc
      _ ≤ ∑ _i ∈ insideᶜ, (m.electrons : ℝ) * (R - B)⁻¹ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := hX i (Finset.mem_compl.mp hi)
        unfold A
        rw [Molecule.electrons, Nat.cast_sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hd : R - B ≤ dist (x i) (Y.val a) := by
          rw [dist_eq_norm]
          have ht : ‖x i‖ ≤ ‖x i - Y.val a‖ + ‖Y.val a‖ := by
            simpa only [sub_add_cancel] using norm_add_le (x i - Y.val a) (Y.val a)
          linarith only [ht, hi', hY a]
        exact (inv_le_inv₀ ((sub_pos.mpr hBR).trans_le hd) (sub_pos.mpr hBR)).mpr hd
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum := Finset.sum_add_sum_compl inside A
  have hfull : fragmentElectronicPotential m Y x = (∑ i, ∑ j, P i j) - ∑ i, A i := by
    change repulsionSum (fun _ => 1) x - (∑ i, A i) = _
    simp only [repulsionSum, P, one_mul]
  change (∑ i ∈ inside, ∑ j ∈ inside, P i j) - (∑ i ∈ inside, A i) - _ ≤ _
  rw [hfull, ← hsum]
  linarith only [hp, ha]

theorem restrictedElectronicPotential_eq_cluster (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (x : Positions n) :
    restrictedElectronicPotential m Y S x =
      fragmentElectronicPotential m Y (electronicClusterFinSplit S x).1 := by
  let e := clusterInsideIndex S
  let X := (electronicClusterFinSplit S x).1
  have hs (f : Fin n → ℝ) : (∑ i ∈ S, f i) = ∑ i : Fin S.card, f (e.symm i) := by
    rw [← Finset.sum_coe_sort S f]
    exact Fintype.sum_equiv e _ _ (by intro i; rw [e.symm_apply_apply])
  have hx (i : Fin S.card) : x (e.symm i) = X i := by
    have h := electronicClusterFinSplit_left S x (e.symm i)
    change X (e (e.symm i)) = x (e.symm i) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hlt (i j : Fin S.card) : ((e.symm i : S) : Fin n) < e.symm j ↔ i < j :=
    (clusterInsideIndex_symm_strictMono S).lt_iff_lt
  change _ = repulsionSum (fun _ => 1) X -
    ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (X i) (Y.val a)
  unfold restrictedElectronicPotential repulsionSum
  simp_rw [hs, hx, hlt, one_mul]

theorem fragmentElectronicPotential_ge_cluster_split (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (x : Positions S.card) (y : Positions (n - S.card))
    {B R : ℝ} (hBR : B < R) (hY : ∀ a, ‖Y.val a‖ ≤ B) (hy : ∀ i, R ≤ ‖y i‖) :
    fragmentElectronicPotential m Y x -
        (Sᶜ.card : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤
      fragmentElectronicPotential m Y ((electronicClusterFinSplit S).symm (x, y)) := by
  have h := fragmentElectronicPotential_ge_restricted m Y S
    ((electronicClusterFinSplit S).symm (x, y)) hBR hY fun i hi => by
      rw [electronicClusterFinSplit_symm_outside S x y ⟨i, hi⟩]
      exact hy _
  simpa only [restrictedElectronicPotential_eq_cluster, MeasurableEquiv.apply_symm_apply] using h

end Isomerization
