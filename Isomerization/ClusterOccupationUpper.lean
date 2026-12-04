import Isomerization.ClusterOccupationGeometry
import Isomerization.DissociationUpper

open Set Metric
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Compact one-fragment trials of a prescribed occupation give an actual
normalized fermionic trial in that occupation sector. -/
theorem exists_clusterOccupation_trial_energy_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {B R d : ℝ} (hBR : B < R) (hd : 0 < d)
    (hsep : Pairwise fun j k => 2 * B + d ≤ dist (c j) (c k))
    (hN : ∀ j, Y.val j ∈ closedBall (c (ν j)) B)
    (occ : ι → ℕ) (ψ : ∀ j, Spinor (occ j)) (hψ : ∀ j, testState (ψ j))
    (hS : ∀ j s x, ψ j s x ≠ 0 → ∀ i, x i ∈ closedBall (c j) B) :
    ∀ n (hocc : (∑ j, occ j) = n),
      ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector R c (⟨occ, hocc⟩ : ElectronAllocation ι n)),
        closedMass u = 1 ∧ closedFragmentEnergyForm m Y n u ≤
          (∑ j, fragmentEnergyForm (nuclearFragment m ν j)
            (nuclearFragmentConfiguration m Y ν j) (occ j) (ψ j)) +
          (Fintype.card ι : ℝ) * (((n : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) := by
  classical
  obtain ⟨v, hv, he, hSupp⟩ := exists_multiCluster_trial_energy_le_with_assignment m Y ν
    (fun j => closedBall (c j) B) (fun _ => isClosed_closedBall) hN hd
    (fun _ _ hjk _ hx _ hy => distance_between_closedBalls (hsep hjk) hx hy) occ ψ hψ hS
  intro n hocc
  subst n
  let q : ElectronAllocation ι (∑ j, occ j) := ⟨occ, rfl⟩
  let φ : FermionFormCore (∑ j, occ j) := ⟨v, hv.1, hv.2.1⟩
  refine ⟨formCoreToClosure _ φ, ?_, (closedMass_core φ).trans hv.2.2, ?_⟩
  · change formCoreToClosure _ φ ∈ (closedDirichletFormDomain (clusterOccupationSector R c q) : Set _)
    rw [closedDirichletFormDomain_carrier]
    apply subset_closure
    refine ⟨φ, fun s x hx => ?_, rfl⟩
    obtain ⟨σ, hCount, hxσ⟩ := hSupp s x hx
    refine (mem_clusterOccupationSector R c q x).mpr ⟨σ, ?_, ?_⟩
    · apply Subtype.ext
      funext j
      rw [clusterAssignmentAllocation_apply]
      exact hCount j
    · exact fun i => (mem_closedBall.mp (hxσ i)).trans_lt hBR
  · rw [closedFragmentEnergyForm_core, unnormalizedFragmentEnergyForm_of_testState m Y hv]
    exact he

/-- The matching upper bound holds for every prescribed integer occupation,
uniformly on compact internal shape families. -/
theorem closedDirichletGroundEnergy_le_clusterOccupation_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B d : ℝ, 0 ≤ B ∧ 0 < d ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => 2 * B + d ≤ dist (c j) (c k)) → ∀ R > B,
      ∀ q : ElectronAllocation ι n, (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty ∧
        closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) ≤
          (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) + ε := by
  classical
  have hCard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hHalf : 0 < ε / 2 := half_pos hε
  let δ := (ε / 2) / (Fintype.card ι : ℝ)
  obtain ⟨B₁, hB₁, hTrial⟩ := exists_uniform_occupation_trial_radius_on_compact
    (nuclearFragment m ν) hK n (div_pos hHalf hCard)
  obtain ⟨B₂, _, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let B := max B₁ B₂
  let D : ℝ := (Fintype.card ι : ℝ) * ((n : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2)
  let d := D / (ε / 2) + 1
  have hd : 0 < d := by dsimp only [d, D]; positivity
  refine ⟨B, d, hB₁.trans (le_max_left _ _), hd, fun Q hQ Y c hY hsep R hR q => ?_⟩
  have hCount (j : ι) : q.val j ≤ n :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (q.val k)) (Finset.mem_univ j)).trans_eq q.property
  choose ψ hψ heψ hSupp using fun j => hTrial Q hQ j (q.val j) (hCount j)
  let φ (j : ι) := translateSpinor (c j) (ψ j)
  have hφ (j : ι) : testState (φ j) := translateSpinor_testState (hψ j) (c j)
  have hN : ∀ j, Y.val j ∈ closedBall (c (ν j)) B :=
    nuclei_mem_translated_cluster_balls m ν Q Y c (fun j i => (hNuc Q hQ j i).trans (le_max_right _ _)) hY
  have hS (j : ι) (s) (x) (hx : φ j s x ≠ 0) (i) : x i ∈ closedBall (c j) B :=
    mem_closedBall.mpr ((translateSpinor_support_le (c j) (hSupp j) s x hx i).trans (le_max_left _ _))
  obtain ⟨u, hu, hm, he⟩ := exists_clusterOccupation_trial_energy_le m Y ν c hR hd hsep hN
    q.val φ hφ hS n q.property
  have hTrans (j : ι) : fragmentEnergyForm (nuclearFragment m ν j)
      (nuclearFragmentConfiguration m Y ν j) (q.val j) (φ j) =
      fragmentEnergyForm (nuclearFragment m ν j) (Q j) (q.val j) (ψ j) := by
    rw [hY j]
    exact fragmentEnergyForm_translate (nuclearFragment m ν j) (Q j) (c j) (hψ j)
  simp only [hTrans] at he
  have hSum : (∑ j, fragmentEnergyForm (nuclearFragment m ν j) (Q j) (q.val j) (ψ j)) ≤
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) + ε / 2 := by
    calc
      _ ≤ ∑ j, (fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j) + δ) :=
        Finset.sum_le_sum fun j _ => (heψ j).le
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show (Fintype.card ι : ℝ) * δ = ε / 2 by
          dsimp only [δ]; rw [mul_comm, div_mul_cancel₀ _ hCard.ne']]
  have hErr : (Fintype.card ι : ℝ) * (((n : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) ≤ ε / 2 := by
    rw [← mul_div_assoc]
    change D / d ≤ ε / 2
    apply (div_le_iff₀ hd).mpr
    calc
      D = (ε / 2) * (D / (ε / 2)) := by rw [mul_comm, div_mul_cancel₀ _ hHalf.ne']
      _ ≤ (ε / 2) * d := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hHalf.le
  have hMem : closedFragmentEnergyForm m Y n u ∈ dirichletTrialEnergies m Y (clusterOccupationSector R c q) :=
    ⟨u, ⟨hu, hm⟩, rfl⟩
  refine ⟨⟨_, hMem⟩, (csInf_le ⟨fragmentGroundEnergy m Y n, fun _ =>
    fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩ hMem).trans ?_⟩
  linarith only [he, hSum, hErr]

end Isomerization
