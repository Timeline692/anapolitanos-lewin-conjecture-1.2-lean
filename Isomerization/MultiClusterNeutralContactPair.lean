import Isomerization.MultiClusterContactPairEnergy
import Isomerization.ClosePairNeutralThreshold
import Isomerization.MultiClusterPhysicalShellEntry

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 6000000 in
/-- At a power-separated neutral contact, the actual isolated pair is
strictly below its own two-fragment threshold. Its binding margin
retains half the buffered margin of the original closed trial. -/
theorem uniform_neutral_powerContact_isolatedPair_below_threshold
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : ℝ, 4 ≤ S ∧ ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      ∀ (a b : ι), a ≠ b → dist (c a) (c b) ≤ 2 * s →
      (∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
        s ^ (24 : ℕ) / 4 ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ 4 * Real.sqrt s) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∀ j, ((nuclearFragment m ν j).electrons : ℝ) - q.val j = 0) →
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
        fragmentThreshold (nuclearFragment m ν) Q m.electrons →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) c q),
      closedMass u = 1 → closedFragmentEnergyForm m Y m.electrons u <
        fragmentThreshold (nuclearFragment m ν) Q m.electrons - γ / s ^ (6 : ℕ) →
      let M := nuclearSubset m ν {a, b}
      let W := nuclearSubsetConfiguration m Y ν {a, b}
      let σ := nuclearSubsetInsertLabel m ν a {b}
      groundEnergy M W <
        fragmentThreshold (nuclearFragment M σ) (nuclearFragmentConfiguration M W σ) M.electrons -
          γ / (2 * s ^ (6 : ℕ)) := by
  let N : ℝ := m.electrons
  let S := max 4 (64 * N ^ (2 : ℕ) / γ)
  refine ⟨S, le_max_left _ _, ?_⟩
  intro s hs Y c hShape a b hab hNear hFar hNuc q hNeutral hOpt u hu hm hE M W σ
  have hs₄ : 4 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 4).trans hs₄
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hsPos : 0 < s := zero_lt_one.trans_le hs₁
  have hWide : 16 * (4 * s) ≤ s ^ (24 : ℕ) / 4 := by
    have hs4 : (4 : ℝ) ^ (4 : ℕ) ≤ s ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hs₄ 4
    norm_num at hs4
    have hs5 := mul_le_mul_of_nonneg_right hs4 hs₀
    rw [← pow_succ] at hs5
    have h := hs5.trans (pow_le_pow_right₀ hs₁ (by decide : (5 : ℕ) ≤ 24))
    linarith only [h]
  have hSupport : 4 * Real.sqrt s ≤ 4 * s :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨hs₀, by nlinarith only [hs₁, sq_nonneg (s - 1)]⟩) (by norm_num)
  have hBudget : 8 * N * N / (s ^ (24 : ℕ) / 4) ≤ (γ / s ^ (6 : ℕ)) / 2 := by
    have hη : 64 * N ^ (2 : ℕ) / γ ≤ s ^ (18 : ℕ) :=
      ((le_max_right _ _).trans hs).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hs₁ (by decide : (1 : ℕ) ≤ 18)))
    have hMult := (div_le_iff₀ hγ).mp hη
    have hLe : 32 * N ^ (2 : ℕ) ≤ (γ / 2) * s ^ (18 : ℕ) := by
      linarith only [hMult, mul_comm (s ^ (18 : ℕ)) γ]
    rw [show 8 * N * N / (s ^ (24 : ℕ) / 4) = 32 * N ^ (2 : ℕ) / s ^ (24 : ℕ) by ring,
      show (γ / s ^ (6 : ℕ)) / 2 = (γ / 2) / s ^ (6 : ℕ) by ring]
    apply (div_le_div_iff₀ (pow_pos hsPos _) (pow_pos hsPos _)).mpr
    have hMul := mul_le_mul_of_nonneg_right hLe (pow_nonneg hs₀ 6)
    rw [mul_assoc (γ / 2) (s ^ (18 : ℕ)), ← pow_add] at hMul
    exact hMul
  have hOther (i j : ι) (hij : i ≠ j) (hNot : i ∉ ({a, b} : Finset ι) ∨ j ∉ ({a, b} : Finset ι)) :
      s ^ (24 : ℕ) / 4 ≤ dist (c i) (c j) :=
    hFar i j hij
      (fun he => hNot.elim (fun h => h (by simp [he.1])) (fun h => h (by simp [he.2])))
      (fun he => hNot.elim (fun h => h (by simp [he.1])) (fun h => h (by simp [he.2])))
  have hD : clusterOccupationThreshold m Y ν q = fragmentThreshold (nuclearFragment m ν) Q m.electrons :=
    (clusterOccupationThreshold_translate m Y ν Q c hShape q).trans hOpt
  have hEnergy : closedFragmentEnergyForm m Y m.electrons u <
      clusterOccupationThreshold m Y ν q - γ / s ^ (6 : ℕ) := by rwa [hD]
  have hIsolated := fragmentGroundEnergy_contactPair_lt_of_trial_margin m Y ν c hab
    (by positivity : 0 < 4 * s) hWide hSupport (hNear.trans (by linarith only [hs₀]))
    (fun j => (hNuc j).trans hSupport) hOther q hu hm hBudget hEnergy
  have hCount (j : ι) : q.val j = (nuclearFragment m ν j).electrons := by
    have hEq := (sub_eq_zero.mp (hNeutral j)).symm
    exact_mod_cast hEq
  have hTotal : q.val a + q.val b = M.electrons := by
    rw [hCount a, hCount b]
    exact (nuclearSubsetPair_electrons_eq m ν hab).symm
  have hOptimal (p : ElectronAllocation ι m.electrons) :
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j)
        (nuclearFragment m ν j).electrons) ≤ clusterOccupationThreshold m Y ν p := by
    have hSum : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j)
        (nuclearFragment m ν j).electrons) = clusterOccupationThreshold m Y ν q := by
      unfold clusterOccupationThreshold
      simp_rw [hCount]
    rw [hSum, hD, clusterOccupationThreshold_translate m Y ν Q c hShape p]
    exact dissociationThreshold_le_allocation _ _ p
  have hPairThreshold := fragmentThreshold_closePair_eq_neutral_of_full_neutral_optimal m Y ν hab hOptimal
  change fragmentGroundEnergy M W (q.val a + q.val b) <
    fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (q.val a) +
      fragmentGroundEnergy (nuclearFragment m ν b) (nuclearFragmentConfiguration m Y ν b) (q.val b) -
      (γ / s ^ (6 : ℕ)) / 2 at hIsolated
  rw [hTotal, fragmentGroundEnergy_neutral, hCount a, hCount b] at hIsolated
  change fragmentThreshold (nuclearFragment M σ) (nuclearFragmentConfiguration M W σ) M.electrons =
    fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
      (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (nuclearFragmentConfiguration m Y ν b)
        (nuclearFragment m ν b).electrons at hPairThreshold
  rw [hPairThreshold, show γ / (2 * s ^ (6 : ℕ)) = (γ / s ^ (6 : ℕ)) / 2 by ring]
  exact hIsolated

end Isomerization
