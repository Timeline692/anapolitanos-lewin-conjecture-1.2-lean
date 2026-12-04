import Isomerization.Allocations
import Isomerization.ClusterDirichletApproximation
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Function Metric Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- A labelled cell assigns each electron to the open ball of one cluster. -/
def clusterAssignmentCell (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) : Set (Positions n) :=
  {x | ∀ i, dist (x i) (c (σ i)) < R}

/-- The corresponding cell with each open ball replaced by its closed ball. -/
def clusterAssignmentClosedCell (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) : Set (Positions n) :=
  {x | ∀ i, dist (x i) (c (σ i)) ≤ R}

theorem clusterAssignmentCell_isOpen (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) :
    IsOpen (clusterAssignmentCell R c σ) := by
  have heq : clusterAssignmentCell R c σ = ⋂ i, (fun x : Positions n => x i) ⁻¹' ball (c (σ i)) R := by
    ext x
    simp only [clusterAssignmentCell, mem_setOf_eq, mem_iInter, mem_preimage, mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_apply i)

theorem clusterAssignmentClosedCell_isClosed (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) :
    IsClosed (clusterAssignmentClosedCell R c σ) := by
  have heq : clusterAssignmentClosedCell R c σ =
      ⋂ i, (fun x : Positions n => x i) ⁻¹' closedBall (c (σ i)) R := by
    ext x
    simp only [clusterAssignmentClosedCell, mem_setOf_eq, mem_iInter, mem_preimage, mem_closedBall]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_closedBall.preimage (continuous_apply i)

theorem clusterAssignmentCell_subset_closedCell (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) :
    clusterAssignmentCell R c σ ⊆ clusterAssignmentClosedCell R c σ :=
  fun _ hx i => (hx i).le

theorem clusterAssignmentCell_closure {R : ℝ} (hR : 0 < R) (c : ι → Spatial) (σ : Fin n → ι) :
    closure (clusterAssignmentCell R c σ) = clusterAssignmentClosedCell R c σ := by
  have h₁ : clusterAssignmentCell R c σ = univ.pi (fun i => ball (c (σ i)) R) := by
    ext x
    simp only [clusterAssignmentCell, mem_setOf_eq, mem_pi, mem_univ, true_implies, mem_ball]
  have h₂ : clusterAssignmentClosedCell R c σ = univ.pi (fun i => closedBall (c (σ i)) R) := by
    ext x
    simp only [clusterAssignmentClosedCell, mem_setOf_eq, mem_pi, mem_univ, true_implies, mem_closedBall]
  rw [h₁, h₂, closure_pi_set]
  simp only [closure_ball _ hR.ne']

theorem clusterAssignmentCell_perm_iff (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    x ∘ p ∈ clusterAssignmentCell R c (σ ∘ p) ↔ x ∈ clusterAssignmentCell R c σ := by
  change (∀ i, dist (x (p i)) (c (σ (p i))) < R) ↔ _
  exact (p.surjective.forall (p := fun i => dist (x i) (c (σ i)) < R)).symm

theorem clusterAssignmentClosedCell_perm_iff (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    x ∘ p ∈ clusterAssignmentClosedCell R c (σ ∘ p) ↔ x ∈ clusterAssignmentClosedCell R c σ := by
  change (∀ i, dist (x (p i)) (c (σ (p i))) ≤ R) ↔ _
  exact (p.surjective.forall (p := fun i => dist (x i) (c (σ i)) ≤ R)).symm

theorem pairwise_disjoint_clusterClosedBalls (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 2 * R < dist (c a) (c b)) :
    Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R) := by
  intro a b hab
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have htriangle := dist_triangle (c a) x (c b)
  rw [dist_comm (c a) x] at htriangle
  linarith only [hsep hab, mem_closedBall.mp hx, mem_closedBall.mp hy, htriangle]

theorem pairwise_disjoint_clusterAssignmentClosedCell (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R)) :
    Pairwise fun σ τ : Fin n → ι => Disjoint (clusterAssignmentClosedCell R c σ)
      (clusterAssignmentClosedCell R c τ) := by
  intro σ τ hστ
  refine Set.disjoint_left.mpr fun x hσ hτ => hστ ?_
  funext i
  by_contra hi
  exact Set.disjoint_left.mp (hsep hi) (mem_closedBall.mpr (hσ i)) (mem_closedBall.mpr (hτ i))

variable [Fintype ι]

/-- Count the electrons assigned to each labelled cluster. -/
def clusterAssignmentAllocation (σ : Fin n → ι) : ElectronAllocation ι n := by
  classical
  refine ⟨fun a => (Finset.univ.filter fun i => σ i = a).card, ?_⟩
  simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ σ

theorem clusterAssignmentAllocation_apply [DecidableEq ι] (σ : Fin n → ι) (a : ι) :
    (clusterAssignmentAllocation σ).val a = (Finset.univ.filter fun i => σ i = a).card := by
  unfold clusterAssignmentAllocation
  exact congrArg Finset.card (Finset.filter_congr_decidable (Finset.univ : Finset (Fin n))
    (fun i => σ i = a) (fun i => Classical.propDecidable (σ i = a)))

theorem clusterAssignmentAllocation_perm (σ : Fin n → ι) (p : Equiv.Perm (Fin n)) :
    clusterAssignmentAllocation (σ ∘ p) = clusterAssignmentAllocation σ := by
  classical
  apply Subtype.ext
  funext a
  simp only [clusterAssignmentAllocation_apply, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp p (fun i => if σ i = a then (1 : ℕ) else 0)

/-- An occupation sector collects all assignments with the same cluster counts. -/
def clusterOccupationSector (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) : Set (Positions n) :=
  ⋃ σ : {σ : Fin n → ι // clusterAssignmentAllocation σ = q}, clusterAssignmentCell R c σ.val

/-- The occupation sector with closed cluster balls. -/
def clusterOccupationClosedSector (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    Set (Positions n) :=
  ⋃ σ : {σ : Fin n → ι // clusterAssignmentAllocation σ = q}, clusterAssignmentClosedCell R c σ.val

theorem mem_clusterOccupationSector (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (x : Positions n) : x ∈ clusterOccupationSector R c q ↔
      ∃ σ : Fin n → ι, clusterAssignmentAllocation σ = q ∧ x ∈ clusterAssignmentCell R c σ := by
  rw [clusterOccupationSector, mem_iUnion]
  exact ⟨fun ⟨σ, hx⟩ => ⟨σ.val, σ.property, hx⟩, fun ⟨σ, hσ, hx⟩ => ⟨⟨σ, hσ⟩, hx⟩⟩

theorem mem_clusterOccupationClosedSector (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (x : Positions n) : x ∈ clusterOccupationClosedSector R c q ↔
      ∃ σ : Fin n → ι, clusterAssignmentAllocation σ = q ∧ x ∈ clusterAssignmentClosedCell R c σ := by
  rw [clusterOccupationClosedSector, mem_iUnion]
  exact ⟨fun ⟨σ, hx⟩ => ⟨σ.val, σ.property, hx⟩, fun ⟨σ, hσ, hx⟩ => ⟨⟨σ, hσ⟩, hx⟩⟩

theorem clusterOccupationSector_isOpen (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    IsOpen (clusterOccupationSector R c q) :=
  isOpen_iUnion fun σ => clusterAssignmentCell_isOpen R c σ.val

theorem clusterOccupationClosedSector_isClosed (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    IsClosed (clusterOccupationClosedSector R c q) :=
  isClosed_iUnion_of_finite fun σ => clusterAssignmentClosedCell_isClosed R c σ.val

theorem clusterOccupationSector_subset_closedSector (R : ℝ) (c : ι → Spatial)
    (q : ElectronAllocation ι n) :
    clusterOccupationSector R c q ⊆ clusterOccupationClosedSector R c q := by
  intro x hx
  obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationSector R c q x).mp hx
  exact (mem_clusterOccupationClosedSector R c q x).mpr
    ⟨σ, hσ, clusterAssignmentCell_subset_closedCell R c σ hx⟩

theorem clusterOccupationSector_closure {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (q : ElectronAllocation ι n) :
    closure (clusterOccupationSector R c q) = clusterOccupationClosedSector R c q := by
  rw [clusterOccupationSector, clusterOccupationClosedSector, closure_iUnion_of_finite]
  simp only [clusterAssignmentCell_closure hR]

theorem iUnion_clusterOccupationSector (R : ℝ) (c : ι → Spatial) :
    (⋃ q : ElectronAllocation ι n, clusterOccupationSector R c q) = multiClusterInteriorRegion R c := by
  ext x
  simp only [mem_iUnion, mem_clusterOccupationSector, mem_multiClusterInteriorRegion]
  constructor
  · rintro ⟨_, σ, _, hx⟩ i
    exact ⟨σ i, hx i⟩
  · intro hx
    choose σ hσ using hx
    exact ⟨clusterAssignmentAllocation σ, σ, rfl, hσ⟩

theorem clusterOccupationSector_perm_iff (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    x ∘ p ∈ clusterOccupationSector R c q ↔ x ∈ clusterOccupationSector R c q := by
  simp only [mem_clusterOccupationSector]
  constructor
  · rintro ⟨σ, hσ, hx⟩
    have heq : (σ ∘ p.symm) ∘ p = σ := by ext i; simp
    have hx' : x ∘ p ∈ clusterAssignmentCell R c ((σ ∘ p.symm) ∘ p) := by rwa [heq]
    exact ⟨σ ∘ p.symm, (clusterAssignmentAllocation_perm σ p.symm).trans hσ,
      (clusterAssignmentCell_perm_iff R c (σ ∘ p.symm) p x).mp hx'⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨σ ∘ p, (clusterAssignmentAllocation_perm σ p).trans hσ,
      (clusterAssignmentCell_perm_iff R c σ p x).mpr hx⟩

theorem clusterOccupationClosedSector_pairwiseDisjoint (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R)) :
    Pairwise fun q q' : ElectronAllocation ι n =>
      Disjoint (clusterOccupationClosedSector R c q) (clusterOccupationClosedSector R c q') := by
  intro q q' hne
  refine Set.disjoint_left.mpr fun x hq hq' => ?_
  obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationClosedSector R c q x).mp hq
  obtain ⟨τ, hτ, hy⟩ := (mem_clusterOccupationClosedSector R c q' x).mp hq'
  have hστ : σ ≠ τ := by
    intro h
    apply hne
    exact hσ.symm.trans (h ▸ hτ)
  exact Set.disjoint_left.mp (pairwise_disjoint_clusterAssignmentClosedCell R c hsep hστ) hx hy

theorem clusterOccupationSector_pairwiseDisjoint (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R)) :
    Pairwise fun q q' : ElectronAllocation ι n =>
      Disjoint (clusterOccupationSector R c q) (clusterOccupationSector R c q') := by
  intro q q' hne
  exact (clusterOccupationClosedSector_pairwiseDisjoint R c hsep hne).mono
    (clusterOccupationSector_subset_closedSector R c q) (clusterOccupationSector_subset_closedSector R c q')

theorem clusterOccupationSector_pairwiseDisjoint_closures (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 2 * R < dist (c a) (c b)) :
    Pairwise fun q q' : ElectronAllocation ι n =>
      Disjoint (closure (clusterOccupationSector R c q)) (closure (clusterOccupationSector R c q')) := by
  intro q q' hne
  have hsubset (p : ElectronAllocation ι n) :
      closure (clusterOccupationSector R c p) ⊆ clusterOccupationClosedSector R c p :=
    closure_minimal (clusterOccupationSector_subset_closedSector R c p)
      (clusterOccupationClosedSector_isClosed R c p)
  exact (clusterOccupationClosedSector_pairwiseDisjoint R c
    (pairwise_disjoint_clusterClosedBalls R c hsep) hne).mono (hsubset q) (hsubset q')

theorem clusterOccupationClosedSector_inter_interior (R : ℝ) (c : ι → Spatial)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (q : ElectronAllocation ι n) :
    clusterOccupationClosedSector R c q ∩ multiClusterInteriorRegion R c = clusterOccupationSector R c q := by
  ext x
  rw [mem_inter_iff, ← iUnion_clusterOccupationSector, mem_iUnion]
  constructor
  · rintro ⟨hx, p, hp⟩
    by_cases hqp : q = p
    · exact hqp ▸ hp
    · exact (Set.disjoint_left.mp (clusterOccupationClosedSector_pairwiseDisjoint R c hsep hqp) hx
        (clusterOccupationSector_subset_closedSector R c p hp)).elim
  · intro hx
    exact ⟨clusterOccupationSector_subset_closedSector R c q hx, q, hx⟩

end Isomerization
