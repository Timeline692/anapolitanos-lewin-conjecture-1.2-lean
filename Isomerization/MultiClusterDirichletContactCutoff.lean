import Isomerization.DirichletGroundState
import Isomerization.DirichletOccupationCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

set_option maxHeartbeats 5000000 in
/-- A normalized trial at a buffered contact can be replaced in the same
allocation by a normalized trial with support radius (4\sqrt{s}), retaining
half its uniform inverse-sixth energy margin. -/
theorem uniform_dirichletOccupation_contact_cutoff_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ S : ℝ, 0 < δ ∧ 1 ≤ S ∧ ∀ s ≥ S, ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => s / 2 ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∀ h : ℝ, ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector (s / 16) c q),
      closedMass u = 1 → closedFragmentEnergyForm m Y m.electrons u < h - γ / s ^ (6 : ℕ) →
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) c q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m Y m.electrons v < h - (γ / 2) / s ^ (6 : ℕ) := by
  obtain ⟨a, S₀, R₀, t₀, C, δ, ha, _, _, ht₀, _, hδ, hCut⟩ :=
    uniform_nearOptimalAllocation_dirichlet_cutoff_trial_on_compact m ν hn le_rfl hK hne
  have hLim : Tendsto (fun t : ℝ => t ^ (12 : ℕ) * Real.exp (-a * t) * C) atTop (𝓝 0) := by
    simpa only [show (12 : ℝ) = ((12 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 12 a ha).mul_const C
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hLim.eventually (eventually_lt_nhds (half_pos hγ)))
  let M := max (max t₀ 64) T
  let S := max 1 (max (2 * S₀) (max (16 * R₀) (M ^ (2 : ℕ))))
  have hS : 1 ≤ S := le_max_left _ _
  refine ⟨δ, S, hδ, hS, ?_⟩
  intro s hs Q hQ Y c hShape hSep q hq h u hu hm he
  have hsPos : 0 < s := zero_lt_one.trans_le (hS.trans hs)
  have hsTail : max (2 * S₀) (max (16 * R₀) (M ^ (2 : ℕ))) ≤ s := (le_max_right _ _).trans hs
  let t := Real.sqrt s
  have htSq : t ^ (2 : ℕ) = s := Real.sq_sqrt hsPos.le
  have htM : M ≤ t := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ((le_max_right _ _).trans hsTail))
  have htCut : t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans htM)
  have htLarge : 64 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans htM)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hRoom : 4 * t ≤ s / 16 := by
    have h := mul_le_mul_of_nonneg_right htLarge ht
    rw [← pow_two, htSq] at h
    linarith only [h]
  have hSep₀ : Pairwise fun j k => S₀ ≤ dist (c j) (c k) := by
    have hS₀ : 2 * S₀ ≤ s := (le_max_left _ _).trans hsTail
    exact fun _ _ hjk => (by linarith only [hS₀] : S₀ ≤ s / 2).trans (hSep hjk)
  have hRadius : R₀ ≤ s / 16 := by
    have hR₀ : 16 * R₀ ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hsTail)
    linarith only [hR₀]
  have hSepR : Pairwise fun j k => 4 * (s / 16) ≤ dist (c j) (c k) :=
    fun _ _ hjk => (by linarith only [hsPos] : 4 * (s / 16) ≤ s / 2).trans (hSep hjk)
  have hBounded : Bornology.IsBounded (clusterOccupationSector (s / 16) c q) := by
    apply (multiClusterInteriorRegion_isBounded (n := m.electrons) _ c).subset
    intro x hx
    obtain ⟨η, _, hη⟩ := (mem_clusterOccupationSector (s / 16) c q x).mp hx
    exact (mem_multiClusterInteriorRegion (s / 16) c x).mpr fun i => ⟨η i, hη i⟩
  have hTrial : (dirichletTrialEnergies m Y (clusterOccupationSector (s / 16) c q)).Nonempty :=
    ⟨_, u, ⟨hu, hm⟩, rfl⟩
  obtain ⟨w, hw, hwM, hwE⟩ := exists_closedDirichlet_groundMinimizer m Y hBounded hTrial
  have hMin := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y hu
    (hm.symm ▸ zero_lt_one)).2
  rw [hm, div_one] at hMin
  obtain ⟨v, hv, hvM, _, hvE, _⟩ :=
    hCut Q hQ Y c hShape hSep₀ (s / 16) hRadius hSepR q hq w hw hwM hwE t htCut hRoom
  have hLoss : C * Real.exp (-a * t) < (γ / 2) / s ^ (6 : ℕ) := by
    apply (lt_div_iff₀ (pow_pos hsPos _)).mpr
    have hPow : s ^ (6 : ℕ) = t ^ (12 : ℕ) := by rw [← htSq, ← pow_mul]
    rw [hPow]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hT t ((le_max_right _ _).trans htM)
  have hHalf : (γ / 2) / s ^ (6 : ℕ) + (γ / 2) / s ^ (6 : ℕ) = γ / s ^ (6 : ℕ) := by ring
  exact ⟨v, hv, hvM, by linarith only [hvE, hMin, he, hLoss, hHalf]⟩

end Isomerization
