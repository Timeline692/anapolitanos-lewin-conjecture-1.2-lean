import Isomerization.ClusterOccupationDirichlet
import Isomerization.ClusterOccupationLower
import Isomerization.ClusterOccupationUpper

open Set Metric
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

omit [Nonempty ι] in
theorem clusterOccupationThreshold_translate (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j)) (c : ι → Spatial)
    (hY : ∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j))
    (q : ElectronAllocation ι n) : clusterOccupationThreshold m Y ν q =
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j) := by
  unfold clusterOccupationThreshold
  apply Finset.sum_congr rfl
  intro j _
  rw [hY j, fragmentGroundEnergy_translate]

/-- An actual minimizing Dirichlet sector has isolated allocation energy within
the explicit localization and cross-attraction errors of the isolated threshold. -/
theorem uniform_clusterOccupation_groundMinimizer_threshold_bound_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a L R₀ C B : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R → B < 4 * R →
        (Pairwise fun j k => 16 * R ≤ dist (c j) (c k)) →
        ∃ q : ElectronAllocation ι n, ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector (4 * R) c q),
          closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w =
            closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * R) c) ∧
          (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
            fragmentThreshold (nuclearFragment m ν) Q n + ε + C * Real.exp (-2 * a * R) / R ^ 2 +
              (n : ℝ) * ((m.electrons : ℝ) * (4 * R - B)⁻¹) := by
  obtain ⟨a, L, R₀, C, ha, hL, hR₀, hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ hK hne
  obtain ⟨L₁, _, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n hK hε
  obtain ⟨B, hB, hNuclei⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  refine ⟨a, max L L₁, R₀, C, B, ha, hL.trans_le (le_max_left _ _), hR₀, hC, hB,
    fun Q hQ Y c hY hSepL R hR hBR hSepR => ?_⟩
  have hPos : 0 < R := hR₀.trans_le hR
  obtain ⟨hTrials, _, hi⟩ := hApprox Q hQ Y c hY
    (fun _ _ h => (le_max_left L L₁).trans (hSepL h)) R hR
  have hSepClose : Pairwise fun j k => 2 * (4 * R) < dist (c j) (c k) := by
    intro j k hjk
    have h := hSepR hjk
    linarith only [h, hPos]
  have hSepFour : Pairwise fun j k => 4 * (4 * R) ≤ dist (c j) (c k) := by
    intro j k hjk
    simpa only [← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num] using hSepR hjk
  obtain ⟨q, w, hw, hm, he, _⟩ := exists_clusterOccupation_groundMinimizer m Y (4 * R) c
    hSepClose hTrials
  refine ⟨q, w, hw, hm, he, ?_⟩
  have hGround := hUpper Q hQ Y c hY (fun _ _ h => (le_max_right L L₁).trans (hSepL h))
  have hNear (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ B :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hNuclei Q hQ) hY j)
  have hLower := closedFragmentEnergyForm_ge_clusterOccupation m Y ν c (by positivity) hBR
    hSepFour hNear q hw
  rw [hm, mul_one, he] at hLower
  rw [clusterOccupationThreshold_translate m Y ν Q c hY q] at hLower
  linarith only [hLower, hi, hGround]

/-- Every occupation-sector Rayleigh bottom converges uniformly to the sum
of the isolated fragment energies for that same occupation. -/
theorem clusterOccupation_dirichlet_energy_near_isolated_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      ∀ R ≥ R₀, (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι n, (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty ∧
        |closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) -
          ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)| ≤ ε := by
  obtain ⟨B₁, d, hB₁, hd, hUpper⟩ := closedDirichletGroundEnergy_le_clusterOccupation_on_compact m ν n hK hε
  obtain ⟨B₂, hB₂, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let D : ℝ := (n : ℝ) * m.electrons
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let R₀ := 1 + B₁ + B₂ + d + D / ε
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨R₀, hR₀, fun Q hQ Y c hY R hR hsep q => ?_⟩
  change 1 + B₁ + B₂ + d + D / ε ≤ R at hR
  have hDe : 0 ≤ D / ε := div_nonneg hD hε.le
  have hRb₁ : B₁ < R := by linarith only [hR, hB₂, hd, hDe]
  have hRb₂ : B₂ < R := by linarith only [hR, hB₁, hd, hDe]
  have hPos : 0 < R := hB₁.trans_lt hRb₁
  have hsep' : Pairwise fun j k => 2 * B₁ + d ≤ dist (c j) (c k) := by
    intro j k hjk
    linarith only [hR, hB₁, hB₂, hd, hDe, hsep hjk]
  obtain ⟨hActive, hHigh⟩ := hUpper Q hQ Y c hY hsep' R hRb₁ q
  have hNear (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ B₂ :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hNuc Q hQ) hY j)
  have hLow := closedDirichletGroundEnergy_ge_clusterOccupation m Y ν c hPos hRb₂ hsep hNear q hActive
  rw [clusterOccupationThreshold_translate m Y ν Q c hY q] at hLow
  have hErr : (n : ℝ) * ((m.electrons : ℝ) * (R - B₂)⁻¹) ≤ ε := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    change D / (R - B₂) ≤ ε
    apply (div_le_iff₀ (sub_pos.mpr hRb₂)).mpr
    have hquot : D / ε ≤ R - B₂ := by linarith only [hR, hB₁, hd]
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hquot
  exact ⟨hActive, abs_le.mpr ⟨by linarith only [hLow, hErr], by linarith only [hHigh]⟩⟩

omit [Nonempty ι] in
private theorem positive_allocation_gap (e : ι → ℕ → ℝ) (n : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ q : ElectronAllocation ι n,
      dissociationThreshold e n < (∑ j, e j (q.val j)) →
      dissociationThreshold e n + g ≤ ∑ j, e j (q.val j) := by
  let E (q : ElectronAllocation ι n) := ∑ j, e j (q.val j)
  let T := dissociationThreshold e n
  let V := E '' {q | T < E q}
  have hV : V.Finite := (Set.finite_range E).subset (Set.image_subset_range _ _)
  by_cases hne : V.Nonempty
  · have hmin := hV.isCompact.sInf_mem hne
    have hpos : T < sInf V := by
      obtain ⟨q, hq, hqE⟩ := hmin
      exact hqE ▸ hq
    refine ⟨sInf V - T, sub_pos.mpr hpos, fun q hq => ?_⟩
    have hqE : sInf V ≤ E q := csInf_le hV.bddBelow ⟨q, hq, rfl⟩
    change T + (sInf V - T) ≤ E q
    linarith only [hqE]
  · exact ⟨1, zero_lt_one, fun q hq => (hne ⟨E q, q, hq, rfl⟩).elim⟩

/-- At fixed internal geometries, a sufficiently separated Dirichlet ground
state can be chosen in an occupation minimizing the isolated dissociation energy. -/
theorem exists_clusterOccupation_groundMinimizer_isolated_optimal
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      ∀ R ≥ R₀, (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      ∃ q : ElectronAllocation ι n, ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
        closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w =
          closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) R c) ∧
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
          fragmentThreshold (nuclearFragment m ν) Q n := by
  let e (j : ι) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν j) (Q j) k
  let E (q : ElectronAllocation ι n) := ∑ j, e j (q.val j)
  let T := fragmentThreshold (nuclearFragment m ν) Q n
  obtain ⟨g, hg, hGap⟩ := positive_allocation_gap e n
  obtain ⟨q₀, hq₀⟩ := dissociationThreshold_attained e n
  obtain ⟨R₀, hR₀, hAll⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact m ν n
    (K := {Q}) isCompact_singleton (show 0 < g / 3 by positivity)
  refine ⟨R₀, hR₀, fun Y c hY R hR hsep => ?_⟩
  have hBounds := hAll Q (mem_singleton Q) Y c hY R hR hsep
  obtain ⟨hActive, hUpper⟩ := hBounds q₀
  have hSub : clusterOccupationSector R c q₀ ⊆ multiClusterInteriorRegion (n := n) R c := by
    rw [← iUnion_clusterOccupationSector R c]
    exact subset_iUnion (clusterOccupationSector R c) q₀
  have hTrials : (dirichletTrialEnergies m Y (multiClusterInteriorRegion (n := n) R c)).Nonempty := by
    obtain ⟨_, u, ⟨hu, hm⟩, rfl⟩ := hActive
    exact ⟨_, u, ⟨closedDirichletFormDomain_mono hSub hu, hm⟩, rfl⟩
  have hSepTwo : Pairwise fun j k => 2 * R < dist (c j) (c k) := by
    intro j k hjk
    have hPos := hR₀.trans_le hR
    linarith only [hPos, hsep hjk]
  obtain ⟨q, w, hw, hm, he, heq⟩ := exists_clusterOccupation_groundMinimizer m Y R c hSepTwo hTrials
  refine ⟨q, w, hw, hm, he, ?_⟩
  change E q = T
  refine le_antisymm (le_of_not_gt fun hgt => ?_) (dissociationThreshold_le_allocation e n q)
  have hGapq : T + g ≤ E q := hGap q hgt
  have hqU : closedDirichletGroundEnergy m Y (clusterOccupationSector R c q₀) - E q₀ ≤ g / 3 :=
    (abs_le.mp hUpper).2
  have hqL : -(g / 3) ≤ closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) - E q :=
    (abs_le.mp (hBounds q).2).1
  have hOrder := heq.le.trans (closedDirichletGroundEnergy_le_of_subset m Y hSub hActive)
  have hOpt : E q₀ = T := hq₀
  rw [hOpt] at hqU
  linarith only [hg, hGapq, hqU, hqL, hOrder]

end Isomerization
