import Isomerization.FragmentTranslationLabelledAxisForce
import Isomerization.ClusterOccupationGeometry

open Function Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A closed assignment sector lies in the corresponding open sector
after any strict increase of the ball radius. -/
theorem clusterOccupationClosedSector_subset_open_of_lt {s R : ℝ} (hRoom : s < R)
    (c : ι → Spatial) (q : ElectronAllocation ι n) :
    clusterOccupationClosedSector s c q ⊆ clusterOccupationSector R c q := by
  intro x hx
  obtain ⟨η, hη, hx⟩ := (mem_clusterOccupationClosedSector s c q x).mp hx
  exact (mem_clusterOccupationSector R c q x).mpr ⟨η, hη, fun i => (hx i).trans_lt hRoom⟩

/-- Every nonzero permuted labelled cutoff retains its prescribed
occupation sector because permutations only reorder electron labels. -/
theorem labelledPhysicalOverlapCutoff_permuted_mem_clusterOccupationSector
    {L R : ℝ} (hL : 0 < L) (hRoom : 2 * L ≤ R) (c : ι → Spatial)
    (η : Fin n → ι) {q : ElectronAllocation ι n} (hη : clusterAssignmentAllocation η = q)
    (p : Equiv.Perm (Fin n)) (x : Positions n)
    (hx : labelledPhysicalOverlapCutoff L (c ∘ η) (x ∘ p) ≠ 0) :
    x ∈ clusterOccupationSector R c q := by
  apply (clusterOccupationSector_perm_iff R c q p x).mp
  apply (mem_clusterOccupationSector R c q (x ∘ p)).mpr
  refine ⟨η, hη, ?_⟩
  intro i
  have hi : ballPartition L ((c ∘ η) i) false ((x ∘ p) i) ≠ 0 :=
    fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  exact (mem_ball.mp (ballPartition_inside_support hL ((c ∘ η) i) hi)).trans_le hRoom

/-- Nonzero permuted cutoffs lie in a single closed auxiliary set
enforcing both rigid localisation and the given occupation. -/
theorem labelledPhysicalOverlapCutoff_permuted_mem_closed_rigid_occ_support
    {L : ℝ} (hL : 0 < L) (c : ι → Spatial) (η : Fin n → ι)
    {q : ElectronAllocation ι n} (hη : clusterAssignmentAllocation η = q)
    (p : Equiv.Perm (Fin n)) (x : Positions n)
    (hx : labelledPhysicalOverlapCutoff L (c ∘ η) (x ∘ p) ≠ 0) :
    x ∈ labelledForceRigidSupport L c ∩ clusterOccupationClosedSector (2 * L) c q :=
  ⟨labelledPhysicalOverlapCutoff_permuted_support hL c η p x hx,
    clusterOccupationSector_subset_closedSector (2 * L) c q
      (labelledPhysicalOverlapCutoff_permuted_mem_clusterOccupationSector hL le_rfl c η hη p x hx)⟩

/-- The topological support also fits inside the same rigid closed
occupation set. -/
theorem tsupport_labelledPhysicalOverlapCutoff_permuted_subset_closed_rigid_occ
    {L : ℝ} (hL : 0 < L) (c : ι → Spatial) (η : Fin n → ι)
    {q : ElectronAllocation ι n} (hη : clusterAssignmentAllocation η = q)
    (p : Equiv.Perm (Fin n)) :
    tsupport (fun x : Positions n => labelledPhysicalOverlapCutoff L (c ∘ η) (x ∘ p)) ⊆
      labelledForceRigidSupport L c ∩ clusterOccupationClosedSector (2 * L) c q :=
  closure_minimal (fun x hx =>
    labelledPhysicalOverlapCutoff_permuted_mem_closed_rigid_occ_support hL c η hη p x hx)
    ((isClosed_labelledForceRigidSupport L c).inter (clusterOccupationClosedSector_isClosed (2 * L) c q))

end Isomerization
