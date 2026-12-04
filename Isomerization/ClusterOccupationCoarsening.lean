import Isomerization.ClusterOccupationGeometry
import Isomerization.DirichletSectorVariational

open Function Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Push an exact electron allocation to a coarser set of fragments by
adding the occupations in each fibre of the label map. -/
def electronAllocationPushforward (group : ι → κ) (q : ElectronAllocation ι n) :
    ElectronAllocation κ n := by
  classical
  refine ⟨fun b => ∑ a ∈ Finset.univ.filter (fun a => group a = b), q.val a, ?_⟩
  exact (Finset.sum_fiberwise Finset.univ group q.val).trans q.property

theorem electronAllocationPushforward_apply [DecidableEq κ] (group : ι → κ)
    (q : ElectronAllocation ι n) (b : κ) :
    (electronAllocationPushforward group q).val b =
      ∑ a ∈ Finset.univ.filter (fun a => group a = b), q.val a := by
  unfold electronAllocationPushforward
  exact congrArg (fun F : Finset ι => ∑ a ∈ F, q.val a)
    (Finset.filter_congr_decidable Finset.univ (fun a => group a = b)
      (fun a => Classical.propDecidable (group a = b)))

/-- Coarsening the assignment of each electron has exactly the pushed
forward occupation counts. -/
theorem clusterAssignmentAllocation_comp_eq_pushforward (group : ι → κ) (σ : Fin n → ι) :
    clusterAssignmentAllocation (group ∘ σ) =
      electronAllocationPushforward group (clusterAssignmentAllocation σ) := by
  classical
  apply Subtype.ext
  funext b
  rw [electronAllocationPushforward_apply]
  simp_rw [clusterAssignmentAllocation_apply]
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
    (Finset.univ.filter fun a : ι => group a = b) σ
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using h.symm

/-- If every original open ball lies in its coarser ball, the open
occupation sector is contained in the pushed-forward occupation sector. -/
theorem clusterOccupationSector_subset_coarse (group : ι → κ) (q : ElectronAllocation ι n)
    {s R : ℝ} (c : ι → Spatial) (C : κ → Spatial)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R) :
    clusterOccupationSector s c q ⊆ clusterOccupationSector R C (electronAllocationPushforward group q) := by
  intro x hx
  obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationSector s c q x).mp hx
  apply (mem_clusterOccupationSector R C (electronAllocationPushforward group q) x).mpr
  refine ⟨group ∘ σ, (clusterAssignmentAllocation_comp_eq_pushforward group σ).trans
    (congrArg (electronAllocationPushforward group) hσ), fun i => ?_⟩
  exact (dist_triangle (x i) (c (σ i)) (C (group (σ i)))).trans_lt
    ((add_lt_add_right (hx i) _).trans_le (hContain (σ i)))

/-- The same quantitative containment holds for the closed assignment
balls, and hence for the closed occupation sectors. -/
theorem clusterOccupationClosedSector_subset_coarse (group : ι → κ) (q : ElectronAllocation ι n)
    {s R : ℝ} (c : ι → Spatial) (C : κ → Spatial)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R) :
    clusterOccupationClosedSector s c q ⊆
      clusterOccupationClosedSector R C (electronAllocationPushforward group q) := by
  intro x hx
  obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationClosedSector s c q x).mp hx
  apply (mem_clusterOccupationClosedSector R C (electronAllocationPushforward group q) x).mpr
  refine ⟨group ∘ σ, (clusterAssignmentAllocation_comp_eq_pushforward group σ).trans
    (congrArg (electronAllocationPushforward group) hσ), fun i => ?_⟩
  exact (dist_triangle (x i) (c (σ i)) (C (group (σ i)))).trans
    ((add_le_add_right (hx i) _).trans (hContain (σ i)))

/-- Completion of the supported fermionic core preserves the inclusion
of a fine occupation sector into the coarser sector. -/
theorem closedDirichletFormDomain_le_coarseClusterOccupationSector
    (group : ι → κ) (q : ElectronAllocation ι n)
    {s R : ℝ} (c : ι → Spatial) (C : κ → Spatial)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R) :
    closedDirichletFormDomain (clusterOccupationSector s c q) ≤
      closedDirichletFormDomain (clusterOccupationSector R C (electronAllocationPushforward group q)) :=
  closedDirichletFormDomain_mono (clusterOccupationSector_subset_coarse group q c C hContain)

omit [Fintype κ] in
/-- A coordinate in a specified coarse assignment cell still has its
original fine-ball support, and that fine ball belongs to the same coarse label. -/
theorem mem_fineClusterBalls_of_mem_coarseAssignmentCell (group : ι → κ)
    (q : ElectronAllocation ι n) {s R : ℝ} (c : ι → Spatial) (C : κ → Spatial)
    (hContain : ∀ a, s + dist (c a) (C (group a)) ≤ R) (hR : 0 < R)
    (hSep : Pairwise fun a b => 4 * R ≤ dist (C a) (C b))
    {x : Positions n} (hx : x ∈ clusterOccupationSector s c q)
    (η : Fin n → κ) (hη : x ∈ clusterAssignmentCell R C η) (i : Fin n) :
    x i ∈ ⋃ a : {a : ι // group a = η i}, ball (c a.val) s := by
  obtain ⟨σ, _, hσ⟩ := (mem_clusterOccupationSector s c q x).mp hx
  have hDist : dist (x i) (C (group (σ i))) < R :=
    (dist_triangle (x i) (c (σ i)) (C (group (σ i)))).trans_lt
      ((add_lt_add_right (hσ i) _).trans_le (hContain (σ i)))
  have hDis := pairwise_disjoint_clusterClosedBalls R C
    (fun a b hab => by linarith only [hR, hSep hab])
  have hEq : group (σ i) = η i := by
    by_contra hne
    exact Set.disjoint_left.mp (hDis hne) (mem_closedBall.mpr hDist.le) (mem_closedBall.mpr (hη i).le)
  exact mem_iUnion.mpr ⟨⟨σ i, hEq⟩, mem_ball.mpr (hσ i)⟩

end Isomerization
