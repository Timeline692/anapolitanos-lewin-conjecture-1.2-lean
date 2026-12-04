import Isomerization.ExteriorPotential
import Isomerization.NuclearFragments

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- Electron labels assigned to the indicated cluster. Unassigned labels belong to no region. -/
def electronicRegionIndices (ℓ : Fin n → Option ι) (a : ι) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ℓ i = some a)

@[simp]
theorem mem_electronicRegionIndices (ℓ : Fin n → Option ι) (a : ι) (i : Fin n) :
    i ∈ electronicRegionIndices ℓ a ↔ ℓ i = some a := by
  classical
  simp [electronicRegionIndices]

/-- Disjoint regional sums are bounded by the total sum for nonnegative terms. -/
theorem sum_electronicRegion_le [Fintype ι] (ℓ : Fin n → Option ι)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ a, ∑ i ∈ electronicRegionIndices ℓ a, g i) ≤ ∑ i, g i := by
  classical
  simp only [electronicRegionIndices, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  cases h : ℓ i with
  | none => simpa [h] using hg i
  | some a =>
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

private theorem sum_region_pair_repulsion_le [Fintype ι]
    (ℓ : Fin n → Option ι) (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j) :
    (∑ a, ∑ i ∈ electronicRegionIndices ℓ a, ∑ j ∈ electronicRegionIndices ℓ a, P i j) ≤
      ∑ i, ∑ j, P i j := by
  calc
    _ ≤ ∑ a, ∑ i ∈ electronicRegionIndices ℓ a, ∑ j, P i j := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hP i j)))
    _ ≤ _ := sum_electronicRegion_le ℓ _ (fun i => Finset.sum_nonneg (fun j _ => hP i j))

private theorem sum_region_attraction_eq [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ℓ : Fin n → Option ι) (ν : Fin m.nuclei → ι) (A : Fin n → Fin m.nuclei → ℝ) :
    (∑ a, ∑ i ∈ electronicRegionIndices ℓ a, ∑ j ∈ nuclearFragmentIndices m ν a, A i j) =
      ∑ i, ∑ j, if ℓ i = some (ν j) then A i j else 0 := by
  classical
  calc
    _ = ∑ a, ∑ i, ∑ j, if ℓ i = some a ∧ ν j = a then A i j else 0 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [electronicRegionIndices, nuclearFragmentIndices, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : ℓ i = some a
      · simp only [hi, true_and]
        exact Finset.sum_congr rfl (fun j _ => by by_cases hj : ν j = a <;> simp [hj])
      · simp [hi]
    _ = ∑ i, ∑ j, ∑ a, if ℓ i = some a ∧ ν j = a then A i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [Finset.sum_eq_single (ν j)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp

private theorem dist_bound_of_mismatched_region
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (ℓ : Fin n → Option ι)
    (c : ι → Spatial) (x : Positions n) {B R : ℝ} (hR : 0 ≤ R)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (hinside : ∀ i a, ℓ i = some a → dist (x i) (c a) ≤ 2 * R)
    (houtside : ∀ i, ℓ i = none → ∀ a, R ≤ dist (x i) (c a))
    (hcenters : ∀ a b, a ≠ b → 4 * R ≤ dist (c a) (c b))
    (i : Fin n) (j : Fin m.nuclei) (hij : ℓ i ≠ some (ν j)) :
    R - B ≤ dist (x i) (Y.val j) := by
  have hdist : R ≤ dist (x i) (c (ν j)) := by
    cases hℓ : ℓ i with
    | none => exact houtside i hℓ (ν j)
    | some a =>
        have ha : a ≠ ν j := fun h => hij (hℓ.trans (congrArg some h))
        have ht := dist_triangle (c a) (x i) (c (ν j))
        rw [dist_comm (c a) (x i)] at ht
        linarith only [ht, hcenters a (ν j) ha, hinside i a hℓ, hR]
  linarith only [hdist, dist_triangle (x i) (Y.val j) (c (ν j)), hY j]

private theorem restrictedElectronicPotential_nuclearFragment_eq (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (a : ι) (S : Finset (Fin n)) (x : Positions n) :
    restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) S x =
      (∑ i ∈ S, ∑ j ∈ S, if i < j then invDistance (x i) (x j) else 0) -
        ∑ i ∈ S, ∑ j ∈ nuclearFragmentIndices m ν a, (m.charge j : ℝ) * invDistance (x i) (Y.val j) := by
  simp only [restrictedElectronicPotential, nuclearFragment_charge, nuclearFragmentConfiguration_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => sum_nuclearFragment_embedding m ν a
    (fun j => (m.charge j : ℝ) * invDistance (x i) (Y.val j)))

/-- Dropping cross-cluster repulsions and omitting cross-cluster nuclear
attraction incurs at most the pointwise inverse-distance error. -/
theorem fragmentElectronicPotential_ge_nuclearFragments [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (ℓ : Fin n → Option ι)
    (c : ι → Spatial) (x : Positions n) {B R : ℝ} (hR : 0 ≤ R) (hBR : B < R)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (hinside : ∀ i a, ℓ i = some a → dist (x i) (c a) ≤ 2 * R)
    (houtside : ∀ i, ℓ i = none → ∀ a, R ≤ dist (x i) (c a))
    (hcenters : ∀ a b, a ≠ b → 4 * R ≤ dist (c a) (c b)) :
    (∑ a, restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
      (electronicRegionIndices ℓ a) x) - ((n : ℝ) * (m.electrons : ℝ)) / (R - B) ≤
      fragmentElectronicPotential m Y x := by
  classical
  let P (i j : Fin n) := if i < j then invDistance (x i) (x j) else 0
  let A (i : Fin n) (j : Fin m.nuclei) := (m.charge j : ℝ) * invDistance (x i) (Y.val j)
  have hP (i j : Fin n) : 0 ≤ P i j := by
    by_cases h : i < j
    · simpa only [P, if_pos h] using inv_nonneg.mpr (dist_nonneg (x := x i) (y := x j))
    · simp [P, h]
  have hrep := sum_region_pair_repulsion_le ℓ P hP
  have hAtt : (∑ i, ∑ j, A i j) ≤ (∑ i, ∑ j, if ℓ i = some (ν j) then A i j else 0) +
      ((n : ℝ) * (m.electrons : ℝ)) / (R - B) := by
    calc
      _ ≤ ∑ i, ∑ j, ((if ℓ i = some (ν j) then A i j else 0) + (m.charge j : ℝ) / (R - B)) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        by_cases hij : ℓ i = some (ν j)
        · rw [if_pos hij]
          exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hBR.le))
        · rw [if_neg hij, zero_add, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hBR)
            (dist_bound_of_mismatched_region m Y ν ℓ c x hR hY hinside houtside hcenters i j hij))
              (Nat.cast_nonneg _)
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div,
          ← Nat.cast_sum, ← mul_div_assoc]
        rfl
  have hfull : fragmentElectronicPotential m Y x = (∑ i, ∑ j, P i j) - ∑ i, ∑ j, A i j := by
    change repulsionSum (fun _ => 1) x - (∑ i, ∑ j, A i j) = _
    simp only [repulsionSum, P, one_mul]
  simp_rw [restrictedElectronicPotential_nuclearFragment_eq]
  change (∑ a, ((∑ i ∈ electronicRegionIndices ℓ a, ∑ j ∈ electronicRegionIndices ℓ a, P i j) -
    ∑ i ∈ electronicRegionIndices ℓ a, ∑ j ∈ nuclearFragmentIndices m ν a, A i j)) - _ ≤ _
  rw [Finset.sum_sub_distrib, sum_region_attraction_eq, hfull]
  linarith only [hrep, hAtt]

end Isomerization
