import Isomerization.ClosePairSpectatorNearExpectation
import Isomerization.ClosePairGroupReindex

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
set_option warningAsError true
namespace Isomerization

open private assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound
  from Isomerization.ClosePairSpectatorNearExpectation in
set_option maxHeartbeats 8000000 in
/-- The normalized raw product of an independent spectator and a
correlated close pair has the two exact factor energies plus a
uniform inverse-distance bound at the initial far spectator site. -/
theorem unnormalizedFragmentEnergyForm_groupedSpectator_le_induced_at_far_site
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b k : ι} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hAll : ∀ i, i = a ∨ i = b ∨ i = k) (g : ι → Bool) (hg : ∀ j, g j = true ↔ j = k)
    {R d : ℝ} (hd : 0 < d) (hRd : 4 * R ≤ d)
    (hDa : d ≤ dist (c a) (c k)) (hDb : d ≤ dist (c b) (c k))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) :
    let S := electronicRegionIndices (some ∘ (g ∘ σ)) false
    ∀ (u : Spinor S.card) (v : Spinor (n - S.card)),
      (∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) →
      (∀ t, ContDiff ℝ ∞ (v t) ∧ HasCompactSupport (v t)) → mass u = 1 → mass v = 1 →
      let ψ := clusterProduct S u v
      (∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell R c σ) →
      let M := nuclearSubset m ν {a, b}
      let W := nuclearSubsetConfiguration m Y ν {a, b}
      let N := nuclearFragment m ν k
      let Z := nuclearFragmentConfiguration m Y ν k
      let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
      unnormalizedFragmentEnergyForm m Y n ψ ≤
        fragmentEnergyForm M W S.card u + fragmentEnergyForm N Z (n - S.card) v +
          ((2 / d) * (A a + A b) * A k) := by
  intro S u v hu hv huM hvM ψ hSupp M W N Z A
  let KA := (2 / d) * A a * A k
  let KB := (2 / d) * A b * A k
  let P (t : Spins n) (x : Positions n) := assignedFragmentCrossCoulomb m Y ν σ x a k * ‖ψ t x‖ ^ 2
  let Q (t : Spins n) (x : Positions n) := assignedFragmentCrossCoulomb m Y ν σ x b k * ‖ψ t x‖ ^ 2
  have hψ := clusterProduct_smooth_compact S hu hv
  have hP (t : Spins n) : Integrable (P t) ∧ |∫ x, P t x| ≤ KA * ∫ x, ‖ψ t x‖ ^ 2 :=
    assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound m Y ν σ c a k
      hd hRd hDa hNuc ψ hψ hSupp t
  have hQ (t : Spins n) : Integrable (Q t) ∧ |∫ x, Q t x| ≤ KB * ∫ x, ‖ψ t x‖ ^ 2 :=
    assignedFragmentCrossCoulomb_weighted_integrable_and_abs_bound m Y ν σ c b k
      hd hRd hDb hNuc ψ hψ hSupp t
  have hMass : mass ψ = 1 := by dsimp only [ψ]; rw [mass_clusterProduct, huM, hvM, mul_one]
  have hAP : (∑ t : Spins n, ∫ x, P t x) ≤ KA := by
    calc
      _ ≤ ∑ t, KA * ∫ x, ‖ψ t x‖ ^ 2 := Finset.sum_le_sum fun t _ => (abs_le.mp (hP t).2).2
      _ = KA := by rw [← Finset.mul_sum]; change KA * mass ψ = KA; rw [hMass, mul_one]
  have hBQ : (∑ t : Spins n, ∫ x, Q t x) ≤ KB := by
    calc
      _ ≤ ∑ t, KB * ∫ x, ‖ψ t x‖ ^ 2 := Finset.sum_le_sum fun t _ => (abs_le.mp (hQ t).2).2
      _ = KB := by rw [← Finset.mul_sum]; change KB * mass ψ = KB; rw [hMass, mul_one]
  have hField : (∑ t : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x k * ‖ψ t x‖ ^ 2) =
      (∑ t, ∫ x, P t x) + ∑ t, ∫ x, Q t x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [assignedFragmentCoulombField_eq_two_pair_cross m Y ν σ _ hab hak hbk hAll, add_mul]
    exact integral_add (hP t).1 (hQ t).1
  have hE := unnormalizedFragmentEnergyForm_groupedSpectator_eq_field m Y ν σ k g hg u v hu hv huM hvM
  obtain ⟨hAB, hC⟩ := fragmentEnergyForm_groupedSpectator_eq_induced m Y ν hak hbk hAll g hg
  change unnormalizedFragmentEnergyForm m Y n ψ =
    fragmentEnergyForm (nuclearFragment m (g ∘ ν) false) (nuclearFragmentConfiguration m Y (g ∘ ν) false) S.card u +
    fragmentEnergyForm (nuclearFragment m (g ∘ ν) true) (nuclearFragmentConfiguration m Y (g ∘ ν) true)
      (n - S.card) v + _ at hE
  rw [hAB u, hC v, hField] at hE
  have hCost : KA + KB = (2 / d) * (A a + A b) * A k := by dsimp only [KA, KB]; ring
  rw [← hCost]
  exact hE.le.trans (add_le_add_left (add_le_add hAP hBQ) _)

/-- The two far interactions have a uniform coefficient in the total
nuclear charge and electron count. -/
theorem occupationCoulomb_crossBudget_of_pair
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → ι) (q : ElectronAllocation ι n)
    {a b k : ι} (hab : a ≠ b) {d : ℝ} (hd : 0 < d) :
    let A (i : ι) := ((nuclearFragment m ν i).electrons : ℝ) + q.val i
    (2 / d) * (A a + A b) * A k ≤ 2 * ((m.electrons : ℝ) + n) ^ (2 : ℕ) / d := by
  intro A
  let N : ℝ := (m.electrons : ℝ) + n
  have hA (j : ι) : 0 ≤ A j := by dsimp only [A]; positivity
  have hTotal : (∑ j : ι, A j) = N := by
    dsimp only [A, N]
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, sum_nuclearFragment_electrons, q.property]
  have hPair : A a + A b ≤ N := by
    rw [← hTotal, ← Finset.sum_pair hab]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => hA j)
  have hk : A k ≤ N := hTotal ▸ Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ k)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hMul : (A a + A b) * A k ≤ N * N :=
    mul_le_mul hPair hk (hA k) hN
  calc
    (2 / d) * (A a + A b) * A k = (2 / d) * ((A a + A b) * A k) := by ring
    _ ≤ (2 / d) * (N * N) := mul_le_mul_of_nonneg_left hMul (by positivity)
    _ = _ := by dsimp only [N]; ring

end Isomerization
