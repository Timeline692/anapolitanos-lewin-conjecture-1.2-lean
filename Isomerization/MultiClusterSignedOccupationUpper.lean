import Isomerization.MultiClusterDecoupledTrialUpper

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

set_option maxHeartbeats 5000000 in
/-- The genuine energy admits the signed point-charge upper estimate
uniformly on compact shapes for any near-optimal prescribed allocation.
The square-root cutoff makes both errors smaller than inverse distance. -/
theorem uniform_fragmentGroundEnergy_le_pointChargeEnergy_sqrt_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a C δ L₀ : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 < δ ∧ 1 ≤ L₀ ∧
      ∀ L ≥ L₀, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun i j => L ≤ dist (c i) (c j)) →
      ∀ q : ElectronAllocation ι n,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q n + δ →
      let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
      fragmentGroundEnergy m Y n ≤
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) +
          pointChargeEnergy charge c +
          (C * Real.exp (-a * Real.sqrt L) +
            (8 * ((m.electrons : ℝ) + n) ^ (2 : ℕ)) * Real.sqrt L / L ^ (2 : ℕ)) := by
  classical
  obtain ⟨a, C, δ, T, ha, hC, hδ, hT, hTrial⟩ :=
    uniform_exists_closedOccupation_trial_near_decoupled_on_compact m ν hn hnZ hK hne
  let M := max T 16
  have hM : 1 ≤ M := hT.trans (le_max_left _ _)
  refine ⟨a, C, δ, M ^ (2 : ℕ), ha, hC, hδ, by nlinarith only [hM, sq_nonneg (M - 1)], ?_⟩
  intro L hL Q hQ Y c hShape hSep q hNear charge
  have hLPos : 0 < L := (pow_pos (zero_lt_one.trans_le hM) _).trans_le hL
  let t := Real.sqrt L
  have htM : M ≤ t := Real.le_sqrt_of_sq_le hL
  have htT : T ≤ t := (le_max_left _ _).trans htM
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have htSq : t ^ (2 : ℕ) = L := Real.sq_sqrt hLPos.le
  have hScale : 16 * t ≤ L := by
    have := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans htM : 16 ≤ t) ht₀
    rwa [← pow_two, htSq] at this
  obtain ⟨hd, hSepForm, hNuc, u, hu, hm, hDec⟩ := hTrial t htT Q hQ Y c hShape
    (fun i j hij => hScale.trans (hSep hij)) q hNear
  have hCross := closedOccupationCrossPair_diag_le_pointChargeEnergy
    m Y ν (show 0 ≤ 4 * t by positivity) hLPos
    (show 4 * (4 * t) ≤ L by linarith only [hScale]) hd c q hSep hSepForm hNuc u hu
  dsimp only at hCross
  rw [hm, mul_one] at hCross
  obtain ⟨hRayleigh, hUpper⟩ := fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh
    m Y hu (hm.symm ▸ zero_lt_one)
  rw [hm, div_one] at hUpper
  refine (hRayleigh.trans hUpper).trans ?_
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re] at hDec
  change closedFragmentEnergyForm m Y n u -
    (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc u u).re ≤
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) +
        C * Real.exp (-a * t) at hDec
  have hErr : (2 * (4 * t) / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) =
      (8 * ((m.electrons : ℝ) + n) ^ (2 : ℕ)) * t / L ^ (2 : ℕ) := by ring
  change (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc u u).re ≤
    pointChargeEnergy charge c + (2 * (4 * t) / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) at hCross
  rw [hErr] at hCross
  change closedFragmentEnergyForm m Y n u ≤
    (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) +
      pointChargeEnergy charge c + (C * Real.exp (-a * t) +
        (8 * ((m.electrons : ℝ) + n) ^ (2 : ℕ)) * t / L ^ (2 : ℕ))
  linarith only [hDec, hCross]

end Isomerization
