import Isomerization.ClusterOccupationCoarsening
import Isomerization.ClusterOccupationLower
import Isomerization.NuclearSubset

open Function Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- The coarsened allocation gives a lower bound on the actual
normalized form of the original occupation sector. -/
theorem closedFragmentEnergyForm_ge_coarseOccupation
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (group : ι → κ) (c : ι → Spatial) (C : κ → Spatial) {s R B : ℝ}
    (hR : 0 < R) (hBR : B < R) (hSep : Pairwise fun a b => 4 * R ≤ dist (C a) (C b))
    (hNuc : ∀ j, dist (Y.val j) (C (group (ν j))) ≤ B)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R)
    (q : ElectronAllocation ι n) {u : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q)) (hm : closedMass u = 1) :
    clusterOccupationThreshold m Y (group ∘ ν) (electronAllocationPushforward group q) -
        (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤
      closedFragmentEnergyForm m Y n u := by
  have h := closedFragmentEnergyForm_ge_clusterOccupation m Y (group ∘ ν) C hR hBR hSep hNuc
    (electronAllocationPushforward group q) (closedDirichletFormDomain_le_coarseClusterOccupationSector
      group q c C hContain hu)
  rwa [hm, mul_one] at h

/-- The same lower bound holds at the bottom of the original Dirichlet
sector, without making a choice of sector minimizer. -/
theorem closedDirichletGroundEnergy_ge_coarseOccupation
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (group : ι → κ) (c : ι → Spatial) (C : κ → Spatial) {s R B : ℝ}
    (hR : 0 < R) (hBR : B < R) (hSep : Pairwise fun a b => 4 * R ≤ dist (C a) (C b))
    (hNuc : ∀ j, dist (Y.val j) (C (group (ν j))) ≤ B)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R)
    (q : ElectronAllocation ι n) (hActive : (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty) :
    clusterOccupationThreshold m Y (group ∘ ν) (electronAllocationPushforward group q) -
        (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤
      closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) := by
  apply le_csInf hActive
  rintro _ ⟨u, ⟨hu, hm⟩, rfl⟩
  exact closedFragmentEnergyForm_ge_coarseOccupation m Y ν group c C hR hBR hSep hNuc hContain q hu hm

variable [DecidableEq ι]

/-- The two near labels form the `true` block of a coarse partition. -/
def closePairGroup (i j : ι) (a : ι) : Bool :=
  decide (a ∈ ({i, j} : Finset ι))

omit [Fintype ι] in
private theorem closePairGroup_eq_false_iff {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) (a : ι) :
    closePairGroup i j a = false ↔ a = k := by
  constructor
  · intro h
    rcases hCover a with rfl | rfl | hk
    · simp [closePairGroup] at h
    · simp [closePairGroup] at h
    · exact hk
  · intro h
    subst a
    simp [closePairGroup, hik.symm, hjk.symm]

/-- On a triple of labels the two coarsened occupations are exactly the
pair sum and the spectator's original occupation. -/
theorem electronAllocationPushforward_closePair_values {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (q : ElectronAllocation ι n) :
    (electronAllocationPushforward (closePairGroup i j) q).val true = q.val i + q.val j ∧
      (electronAllocationPushforward (closePairGroup i j) q).val false = q.val k := by
  constructor
  · rw [electronAllocationPushforward_apply]
    have hTrue : (Finset.univ.filter fun a => closePairGroup i j a = true) = ({i, j} : Finset ι) := by
      ext a
      simp [closePairGroup]
    rw [hTrue, Finset.sum_pair hij]
  · rw [electronAllocationPushforward_apply]
    have hFalse : (Finset.univ.filter fun a => closePairGroup i j a = false) = ({k} : Finset ι) := by
      ext a
      simp [closePairGroup_eq_false_iff hik hjk hCover]
    rw [hFalse, Finset.sum_singleton]

/-- The grouped threshold uses the true isolated molecular energy of
the combined pair, including interactions between the two subfragments. -/
theorem clusterOccupationThreshold_closePair (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) (q : ElectronAllocation ι n) :
    clusterOccupationThreshold m Y (closePairGroup i j ∘ ν)
        (electronAllocationPushforward (closePairGroup i j) q) =
      fragmentGroundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j})
        (q.val i + q.val j) +
        fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) := by
  let μ := closePairGroup i j ∘ ν
  have hRange : Set.range (nuclearFragmentEmbedding m μ false) =
      Set.range (nuclearFragmentEmbedding m ν k) := by
    rw [nuclearFragmentEmbedding_range, nuclearFragmentEmbedding_range]
    ext a
    exact closePairGroup_eq_false_iff hik hjk hCover (ν a)
  obtain ⟨e, he⟩ := exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m μ false) (nuclearFragmentEmbedding m ν k)
    (nuclearFragmentEmbedding m μ false).injective (nuclearFragmentEmbedding m ν k).injective hRange
  have hSpectator : fragmentGroundEnergy (nuclearFragment m μ false)
      (nuclearFragmentConfiguration m Y μ false) (q.val k) =
      fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) :=
    (fragmentGroundEnergy_reindex_nuclei (nuclearFragment m μ false) (nuclearFragment m ν k)
      (nuclearFragmentConfiguration m Y μ false) (nuclearFragmentConfiguration m Y ν k) e
      (fun a => congrArg m.charge (he a))
      (fun a => congrArg Y.val (he a)) _).symm
  obtain ⟨hTrue, hFalse⟩ := electronAllocationPushforward_closePair_values hij hik hjk hCover q
  change (∑ a : Bool, fragmentGroundEnergy (nuclearFragment m μ a)
    (nuclearFragmentConfiguration m Y μ a) ((electronAllocationPushforward (closePairGroup i j) q).val a)) = _
  rw [Fintype.sum_bool, hTrue, hFalse, hSpectator]
  rfl

/-- A fine fixed-occupation Dirichlet energy strictly below its isolated
sum by twice the coarse separation error budget yields a strict
isolated-pair margin at the same nuclear configuration. -/
theorem fragmentGroundEnergy_closePair_lt_of_dirichlet_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (c : ι → Spatial) (C : Bool → Spatial) {s R B ε : ℝ}
    (hR : 0 < R) (hBR : B < R) (hSep : Pairwise fun a b => 4 * R ≤ dist (C a) (C b))
    (hNuc : ∀ a, dist (Y.val a) (C (closePairGroup i j (ν a))) ≤ B)
    (hContain : ∀ a, s + dist (c a) (C (closePairGroup i j a)) ≤ R)
    (q : ElectronAllocation ι n) (hActive : (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty)
    (hError : (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤ ε)
    (hEnergy : closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) <
      clusterOccupationThreshold m Y ν q - 2 * ε) :
    fragmentGroundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j})
        (q.val i + q.val j) <
      fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y ν i) (q.val i) +
        fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (q.val j) - ε := by
  have hLow := closedDirichletGroundEnergy_ge_coarseOccupation m Y ν (closePairGroup i j) c C
    hR hBR hSep hNuc hContain q hActive
  rw [clusterOccupationThreshold_closePair m Y ν hij hik hjk hCover q] at hLow
  let A : Finset ι := {i, j, k}
  have hAll : A = Finset.univ := by
    ext a
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact hCover a
  let f (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a)
    (nuclearFragmentConfiguration m Y ν a) (q.val a)
  have hThreshold : clusterOccupationThreshold m Y ν q = f i + f j + f k := calc
    _ = ∑ a ∈ A, f a := congrArg (fun S : Finset ι => ∑ a ∈ S, f a) hAll.symm
    _ = _ := by
      have hNot : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
      rw [show A = insert i {j, k} from rfl, Finset.sum_insert hNot, Finset.sum_pair hjk]
      ring
  rw [hThreshold] at hEnergy
  dsimp only [f] at hEnergy
  linarith only [hEnergy, hLow, hError]

end Isomerization
