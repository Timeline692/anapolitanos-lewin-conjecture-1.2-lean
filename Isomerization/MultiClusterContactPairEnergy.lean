import Isomerization.ClosePairSpectatorEnergy
import Isomerization.MultiClusterBoundaryMerge

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

open private pairSpectatorRepresentative pairSpectatorRepresentative_injective
  from Isomerization.MultiClusterBoundaryMerge in
set_option maxHeartbeats 3500000 in
/-- A buffered normalized occupation trial with one close pair forces an
isolated pair binding margin. The other fragments keep their individual
electron counts and cost only the coarse separation error. -/
theorem fragmentGroundEnergy_contactPair_lt_of_trial_margin
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b) {t d L γ : ℝ}
    (hd : 0 < d) (hL : 16 * d ≤ L) (ht : t ≤ d)
    (hPair : dist (c a) (c b) ≤ d)
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ d)
    (hFar : ∀ i j, i ≠ j → i ∉ ({a, b} : Finset ι) ∨ j ∉ ({a, b} : Finset ι) →
      L ≤ dist (c i) (c j))
    (q : ElectronAllocation ι n) {u : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector t c q)) (hm : closedMass u = 1)
    (hBudget : 8 * (n : ℝ) * m.electrons / L ≤ γ / 2)
    (hEnergy : closedFragmentEnergyForm m Y n u < clusterOccupationThreshold m Y ν q - γ) :
    fragmentGroundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
        (q.val a + q.val b) <
      fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (q.val a) +
      fragmentGroundEnergy (nuclearFragment m ν b) (nuclearFragmentConfiguration m Y ν b) (q.val b) - γ / 2 := by
  let g := pairSpectatorLabel a b
  let rep := pairSpectatorRepresentative a b
  let C (k : PairSpectatorIndex a b) := c (rep k)
  have hL₀ : 0 < L := by linarith only [hL, hd]
  have hSep : Pairwise fun k l => 4 * (L / 4) ≤ dist (C k) (C l) := by
    intro k l hkl
    have hne : rep k ≠ rep l := fun h => hkl (pairSpectatorRepresentative_injective a b h)
    rw [show 4 * (L / 4) = L by ring]
    apply hFar _ _ hne
    cases k with
    | none =>
      cases l with
      | none => exact (hkl rfl).elim
      | some l => exact Or.inr l.property
    | some k => exact Or.inl k.property
  have hMove (k : ι) : dist (c k) (C (g k)) ≤ d := by
    by_cases hk : k ∈ ({a, b} : Finset ι)
    · have hg : g k = none := (pairSpectatorLabel_eq_none a b k).2 hk
      rw [hg]
      change dist (c k) (c a) ≤ d
      rcases Finset.mem_insert.mp hk with rfl | hkb
      · rw [dist_self]; exact hd.le
      · obtain rfl := Finset.mem_singleton.mp hkb
        rw [dist_comm]
        exact hPair
    · have hg : g k = some ⟨k, hk⟩ := (pairSpectatorLabel_eq_some k ⟨k, hk⟩).2 rfl
      rw [hg]
      change dist (c k) (c k) ≤ d
      rw [dist_self]
      exact hd.le
  have hSize (j : Fin m.nuclei) : dist (Y.val j) (C (g (ν j))) ≤ 2 * d :=
    (dist_triangle _ (c (ν j)) _).trans (by linarith only [hNuc j, hMove (ν j)])
  have hContain (k : ι) : t + dist (c k) (C (g k)) ≤ L / 4 := by
    linarith only [ht, hMove k, hL, hd]
  have hGap : 2 * d < L / 4 := by linarith only [hL, hd]
  have hLow := closedFragmentEnergyForm_ge_coarseOccupation m Y ν g c C (by positivity : 0 < L / 4)
    hGap hSep hSize hContain q hu hm
  change clusterOccupationThreshold m Y (pairSpectatorLabel a b ∘ ν)
    (electronAllocationPushforward (pairSpectatorLabel a b) q) -
      (n : ℝ) * ((m.electrons : ℝ) * (L / 4 - 2 * d)⁻¹) ≤ _ at hLow
  rw [clusterOccupationThreshold_pairSpectator m Y ν hab] at hLow
  let E (k : ι) := fragmentGroundEnergy (nuclearFragment m ν k)
    (nuclearFragmentConfiguration m Y ν k) (q.val k)
  have hSum := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset ι)) (f := E)
  rw [Finset.sum_pair hab] at hSum
  change _ + (E a + E b) = clusterOccupationThreshold m Y ν q at hSum
  rw [← hSum] at hEnergy
  have hInv : (L / 4 - 2 * d)⁻¹ ≤ (L / 8)⁻¹ := by
    exact (inv_le_inv₀ (sub_pos.mpr hGap) (by positivity : 0 < L / 8)).2
      (by linarith only [hL])
  have hCost : (n : ℝ) * ((m.electrons : ℝ) * (L / 4 - 2 * d)⁻¹) ≤ γ / 2 := by
    calc
      _ ≤ (n : ℝ) * ((m.electrons : ℝ) * (L / 8)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity)
      _ = 8 * (n : ℝ) * m.electrons / L := by field_simp [hL₀.ne']
      _ ≤ γ / 2 := hBudget
  change _ < E a + E b - γ / 2
  change _ + (∑ k ∈ Finset.univ \ ({a, b} : Finset ι), E k) - _ ≤ _ at hLow
  linarith only [hLow, hEnergy, hCost]

end Isomerization
