import Isomerization.ClusterOccupationGeometry
import Isomerization.DirichletGroundState
import Isomerization.DirichletOpenPartition
import Isomerization.DirichletSectorVariational

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The actual separated Dirichlet spectrum at the bottom is achieved in a
single electron occupation. -/
theorem exists_clusterOccupation_groundMinimizer (m : Molecule) (Y : Configuration m)
    (R : ℝ) (c : ι → Spatial) (hsep : Pairwise fun a b => 2 * R < dist (c a) (c b))
    (hne : (dirichletTrialEnergies m Y (multiClusterInteriorRegion (n := n) R c)).Nonempty) :
    ∃ q : ElectronAllocation ι n, ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
      closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w =
        closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) R c) ∧
      closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) =
        closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) R c) := by
  classical
  letI := Fintype.ofFinite (ElectronAllocation ι n)
  let A (q : ElectronAllocation ι n) := clusterOccupationSector R c q
  have hUnion : (⋃ q, A q) = multiClusterInteriorRegion (n := n) R c :=
    iUnion_clusterOccupationSector R c
  have hClosures : ∀ i j, i ≠ j → Disjoint (closure (A i)) (closure (A j)) :=
    fun _ _ h => clusterOccupationSector_pairwiseDisjoint_closures R c hsep h
  obtain ⟨u, hu, hm, he⟩ := exists_closedDirichlet_groundMinimizer m Y
    (multiClusterInteriorRegion_isBounded (n := n) R c) hne
  rw [← hUnion] at hu he
  obtain ⟨v, hv, hsum⟩ := exists_closedDirichlet_sector_decomposition A hClosures
    (fun q p x => clusterOccupationSector_perm_iff R c q p x) u hu
  rw [← hsum] at hm he
  obtain ⟨q, w, hw, hwm, hwe, heq⟩ := exists_closedDirichlet_sector_minimizer_of_sum
    m Y A hClosures v hv hm he
  rw [hUnion] at hwe heq
  exact ⟨q, w, hw, hwm, hwe, heq⟩

/-- A single occupation sector of the disjoint ball domain carries a normalized
state whose energy differs exponentially little from the unrestricted bottom. -/
theorem uniform_exists_clusterOccupation_groundMinimizer_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R →
        (Pairwise fun j k => 8 * R < dist (c j) (c k)) →
        ∃ q : ElectronAllocation ι n, ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector (4 * R) c q),
          closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w =
            closedDirichletGroundEnergy m Y (clusterOccupationSector (4 * R) c q) ∧
          fragmentGroundEnergy m Y n ≤ closedFragmentEnergyForm m Y n w ∧
          closedFragmentEnergyForm m Y n w ≤ fragmentGroundEnergy m Y n + C * Real.exp (-2 * a * R) / R ^ 2 := by
  obtain ⟨a, L, R₀, C, ha, hL, hR₀, hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ hK hne
  refine ⟨a, L, R₀, C, ha, hL, hR₀, hC, fun Q hQ Y c hY hLsep R hR hsep => ?_⟩
  obtain ⟨hTrials, hLow, hHigh⟩ := hApprox Q hQ Y c hY hLsep R hR
  have hsep' : Pairwise fun j k => 2 * (4 * R) < dist (c j) (c k) := by
    intro j k hjk
    simpa only [← mul_assoc, show (2 : ℝ) * 4 = 8 by norm_num] using hsep hjk
  obtain ⟨q, w, hw, hm, he, heq⟩ := exists_clusterOccupation_groundMinimizer m Y (4 * R) c hsep' hTrials
  exact ⟨q, w, hw, hm, he.trans heq.symm, hLow.trans he.ge, he.le.trans hHigh⟩

end Isomerization
