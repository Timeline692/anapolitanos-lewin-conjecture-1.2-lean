import Isomerization.MultiClusterIonicContact
import Isomerization.NeutralPointChargeSector

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The actual total interfragment charge kernel differs from the centre
monopole sum by at most a constant times the support radius over the
squared least separation. The factor one half accounts for ordered pairs. -/
theorem abs_assignedFragmentCrossCoulomb_sum_sub_monopole_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (c : ι → Spatial) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hSize : 4 * R ≤ L) (hSep : Pairwise fun a b => L ≤ dist (c a) (c b))
    (hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a
    |(∑ a, ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b) / 2 -
       (∑ a, ∑ b ∈ Finset.univ.erase a, Q a * Q b / dist (c a) (c b)) / 2| ≤
      (2 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) := by
  intro Q
  let A (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) + (clusterAssignmentAllocation σ).val a
  let δ (a b : ι) := assignedFragmentCrossCoulomb m Y ν σ x a b - Q a * Q b / dist (c a) (c b)
  have hA (a : ι) : 0 ≤ A a := by dsimp only [A]; positivity
  have hEach (a b : ι) (hab : a ≠ b) : |δ a b| ≤ (4 * R / L ^ (2 : ℕ)) * A a * A b := by
    have hAB := hSep hab
    have hErr := abs_assignedFragmentCrossCoulomb_sub_monopole_le m Y ν σ x c a b
      (hL.trans_le hAB) (hSize.trans hAB) hSupp
    refine hErr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hA a)) (hA b))
    exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL)
      (pow_le_pow_left₀ hL.le hAB _)
  have hTotal : ∑ a, A a = (m.electrons : ℝ) + n := by
    dsimp only [A]
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_nuclearFragment_electrons,
      (clusterAssignmentAllocation σ).property]
  have hBound : |∑ a, ∑ b ∈ Finset.univ.erase a, δ a b| ≤
      (4 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) := by
    calc
      _ ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, |δ a b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, (4 * R / L ^ (2 : ℕ)) * A a * A b :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
          hEach a b (Finset.ne_of_mem_erase hb).symm
      _ ≤ ∑ a, ∑ b, (4 * R / L ^ (2 : ℕ)) * A a * A b :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, hTotal]; ring
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  change |(∑ a, ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b) -
      ∑ a, ∑ b ∈ Finset.univ.erase a, Q a * Q b / dist (c a) (c b)| / 2 ≤ _
  simp only [← Finset.sum_sub_distrib]
  change |∑ a, ∑ b ∈ Finset.univ.erase a, δ a b| / 2 ≤ _
  calc
    _ ≤ ((4 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ)) / 2 :=
      div_le_div_of_nonneg_right hBound (by norm_num)
    _ = _ := by ring

/-- The same bound using the point-charge energy on which the sector
connectivity argument is stated. -/
theorem abs_assignedFragmentCrossCoulomb_sub_pointChargeEnergy_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (c : ι → Spatial) {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L)
    (hSize : 4 * R ≤ L) (hSep : Pairwise fun a b => L ≤ dist (c a) (c b))
    (hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a
    |(∑ a, ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b) / 2 -
      pointChargeEnergy Q c| ≤ (2 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) := by
  intro Q
  have hSum (a : ι) : (∑ b ∈ Finset.univ.erase a, Q a * Q b / dist (c a) (c b)) =
      ∑ b, Q a * Q b / dist (c a) (c b) := by
    have h := Finset.sum_erase_add Finset.univ (fun b => Q a * Q b / dist (c a) (c b))
      (Finset.mem_univ a)
    simpa only [dist_self, div_zero, add_zero] using h
  have hE : pointChargeEnergy Q c = (∑ a, ∑ b ∈ Finset.univ.erase a,
      Q a * Q b / dist (c a) (c b)) / 2 := by
    simp only [pointChargeEnergy, Fintype.sum_prod_type, hSum]
  rw [hE]
  exact abs_assignedFragmentCrossCoulomb_sum_sub_monopole_le m Y ν σ x c hR hL hSize hSep hSupp

/-- Any full-molecule occupation yields a globally neutral list of
centre charges. -/
theorem sum_occupation_pointCharges_eq_zero
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (q : ElectronAllocation ι m.electrons) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - (q.val a : ℝ)
    (∑ a, Q a) = 0 := by
  intro Q
  dsimp only [Q]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_nuclearFragment_electrons,
    q.property, sub_self]

end Isomerization
