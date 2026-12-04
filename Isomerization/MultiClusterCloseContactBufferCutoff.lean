import Isomerization.MultiClusterDirichletContactBuffer
import Isomerization.MultiClusterDirichletContactCutoff
import Isomerization.MultiClusterPhysicalShellEntry

open Set Metric
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

open private clusterOccupationSector_subset_of_radius_le from Isomerization.MultiClusterDirichletContactBuffer in
set_option maxHeartbeats 6000000 in
/-- A single close pair at a strict occupation entrance can be buffered
and cut off before the charged insertion. Every noncore distance stays
at least one quarter of the original power-separated scale. -/
theorem exists_fixedShape_closeContact_buffer_and_cutoff
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) :
    ∃ S γ : ℝ, 4 ≤ S ∧ 0 < γ ∧
      ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      ∀ a b : ι, a ≠ b → dist (c a) (c b) = s →
      (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
        s ^ (24 : ℕ) / 2 - s ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
        fragmentThreshold (nuclearFragment m ν) Q m.electrons →
      ∀ t h : ℝ, t ≤ s / 16 → ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector t c q),
      closedMass u = 1 → closedFragmentEnergyForm m Y m.electrons u < h →
      ∃ (W : Configuration m) (d : ι → Spatial),
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
        (Pairwise fun j k => s / 2 ≤ dist (d j) (d k)) ∧
        dist (d a) (d b) ≤ 2 * s ∧
        (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
          s ^ (24 : ℕ) / 4 ≤ dist (d j) (d k)) ∧
        (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
          closedMass w = 1 ∧ closedFragmentEnergyForm m W m.electrons w < h - γ / s ^ (6 : ℕ) := by
  obtain ⟨δ₁, S₁, u₀, ρ, γ₀, hδ₁, _, _, hρ, hρSmall, hγ₀, hBuffer⟩ :=
    uniform_dirichletOccupation_contact_buffer_on_compact
      m ν hν hn (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  obtain ⟨δ₂, S₂, hδ₂, _, hCut⟩ :=
    uniform_dirichletOccupation_contact_cutoff_on_compact
      m ν hn (K := {Q}) isCompact_singleton (singleton_nonempty Q) hγ₀
  obtain ⟨B, hB, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν)
    (K := {Q}) isCompact_singleton
  let S := max 4 (max S₁ (max S₂ (max (16 * u₀) (B ^ (2 : ℕ)))))
  refine ⟨S, γ₀ / 2, le_max_left _ _, half_pos hγ₀, ?_⟩
  intro s hs Y c hShape a b hab hClosest hAllFar q hOpt t h ht u hu hm hE
  have hs₄ : 4 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 4).trans hs₄
  have hsPos : 0 < s := zero_lt_one.trans_le hs₁
  have hWide : 16 * s ≤ s ^ (24 : ℕ) := by
    have hSixteen : 16 ≤ s ^ (2 : ℕ) := by nlinarith only [hs₄, sq_nonneg (s - 4)]
    have hCube := mul_le_mul_of_nonneg_right hSixteen hsPos.le
    rw [← pow_succ] at hCube
    exact hCube.trans (pow_le_pow_right₀ hs₁ (by decide : (3 : ℕ) ≤ 24))
  have hSep : Pairwise fun j k => s ≤ dist (c j) (c k) := by
    intro j k hjk
    by_cases h₁ : j = a ∧ k = b
    · rcases h₁ with ⟨rfl, rfl⟩
      exact hClosest.ge
    by_cases h₂ : j = b ∧ k = a
    · rw [h₂.1, h₂.2, dist_comm (c b) (c a)]
      exact hClosest.ge
    linarith only [hAllFar j k hjk h₁ h₂, hWide, hsPos]
  have hSRest := (le_max_right (4 : ℝ) _).trans hs
  have hSRest' := (le_max_right S₁ _).trans hSRest
  have hSRest'' := (le_max_right S₂ _).trans hSRest'
  have hs₀ : u₀ ≤ s / 16 := by
    have h := (le_max_left (16 * u₀) _).trans hSRest''
    linarith only [h]
  have hRadius : max t u₀ ≤ s / 16 := max_le ht hs₀
  obtain ⟨W, d, hW, hDrift, hSep', _, hPath, v, hv, hvM, hvE⟩ :=
    hBuffer s ((le_max_left _ _).trans hSRest) Q (mem_singleton _) Y c hShape hSep
      ⟨a, b, hab, hClosest⟩ q (hOpt.trans_le (le_add_of_nonneg_right hδ₁.le)) t h ht u hu hm hE
  have hv' : v ∈ closedDirichletFormDomain (clusterOccupationSector (s / 16) d q) :=
    closedDirichletFormDomain_mono (clusterOccupationSector_subset_of_radius_le hRadius d q) hv
  obtain ⟨w, hw, hwM, hwE⟩ := hCut s ((le_max_left _ _).trans hSRest') Q (mem_singleton _) W d hW hSep'
    q (hOpt.trans_le (le_add_of_nonneg_right hδ₂.le)) h v hv' hvM hvE
  have hρs := mul_le_mul_of_nonneg_right hρSmall hsPos.le
  have hNear : dist (d a) (d b) ≤ 2 * s := by
    have hUpper := (abs_le.mp (hDrift a b)).2
    linarith only [hUpper, hClosest, hρs, hsPos]
  have hFar (i j : ι) (hij : i ≠ j) (h₁ : ¬ (i = a ∧ j = b)) (h₂ : ¬ (i = b ∧ j = a)) :
      s ^ (24 : ℕ) / 4 ≤ dist (d i) (d j) := by
    have hLower := (abs_le.mp (hDrift i j)).1
    linarith only [hLower, hAllFar i j hij h₁ h₂, hWide, hρs, hsPos]
  have hBScale : B ≤ 4 * Real.sqrt s := by
    have hSq : B ^ (2 : ℕ) ≤ s := (le_max_right (16 * u₀) _).trans hSRest''
    exact (Real.le_sqrt_of_sq_le hSq).trans
      (by linarith only [Real.sqrt_nonneg s])
  have hWNuc (j : Fin m.nuclei) : dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q W d
      (fun j i => (hNuc Q (mem_singleton _) j i).trans hBScale) hW j)
  exact ⟨W, d, hW, hSep', hNear, hFar, hWNuc, hPath, w, hw, hwM, hwE⟩

end Isomerization
