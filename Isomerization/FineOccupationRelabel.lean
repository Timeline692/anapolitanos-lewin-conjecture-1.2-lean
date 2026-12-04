import Isomerization.FineOccupationNormalizedRawRepresentative

open MeasureTheory Set

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}

/-- Relabel a fixed electron allocation along a bijection of fragment labels. -/
def relabelFineOccupation (e : α ≃ β) (q : ElectronAllocation β n) : ElectronAllocation α n :=
  ⟨q.val ∘ e, (e.sum_comp q.val).trans q.property⟩

theorem clusterAssignmentAllocation_relabelFineOccupation (e : α ≃ β) (σ : Fin n → β) :
    clusterAssignmentAllocation (e.symm ∘ σ) = relabelFineOccupation e (clusterAssignmentAllocation σ) := by
  classical
  apply Subtype.ext
  funext a
  change (clusterAssignmentAllocation (e.symm ∘ σ)).val a = (clusterAssignmentAllocation σ).val (e a)
  rw [clusterAssignmentAllocation_apply, clusterAssignmentAllocation_apply]
  congr 1
  ext i
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.symm_apply_eq, Finset.mem_univ, true_and]

omit [Fintype α] [Fintype β] in
theorem clusterAssignmentCell_relabelFineOccupation (e : α ≃ β) (c : β → Spatial)
    (σ : Fin n → β) (R : ℝ) :
    clusterAssignmentCell R (c ∘ e) (e.symm ∘ σ) = clusterAssignmentCell R c σ := by
  ext x
  simp only [clusterAssignmentCell, mem_setOf_eq, Function.comp_apply, Equiv.apply_symm_apply]

theorem clusterOccupationSector_relabelFineOccupation (e : α ≃ β) (c : β → Spatial)
    (q : ElectronAllocation β n) (R : ℝ) :
    clusterOccupationSector R (c ∘ e) (relabelFineOccupation e q) = clusterOccupationSector R c q := by
  ext x
  rw [mem_clusterOccupationSector, mem_clusterOccupationSector]
  constructor
  · rintro ⟨τ, hτ, hcell⟩
    let σ := e ∘ τ
    have hEq : e.symm ∘ σ = τ := funext fun i => e.symm_apply_apply (τ i)
    refine ⟨σ, ?_, ?_⟩
    · have hAlloc := clusterAssignmentAllocation_relabelFineOccupation e σ
      rw [hEq, hτ] at hAlloc
      apply Subtype.ext
      funext b
      have h := congrFun (congrArg Subtype.val hAlloc) (e.symm b)
      simpa only [relabelFineOccupation, Function.comp_apply, Equiv.apply_symm_apply] using h.symm
    · rw [← clusterAssignmentCell_relabelFineOccupation e c σ R, hEq]
      exact hcell
  · rintro ⟨σ, hσ, hcell⟩
    exact ⟨e.symm ∘ σ, (clusterAssignmentAllocation_relabelFineOccupation e σ).trans (congrArg _ hσ),
      (clusterAssignmentCell_relabelFineOccupation e c σ R).symm ▸ hcell⟩

theorem occupationAssignmentCellCount_relabelFineOccupation (e : α ≃ β) (q : ElectronAllocation β n) :
    occupationAssignmentCellCount (relabelFineOccupation e q) = occupationAssignmentCellCount q := by
  let f : OccupationAssignment q → OccupationAssignment (relabelFineOccupation e q) := fun σ =>
    ⟨e.symm ∘ σ.val, (clusterAssignmentAllocation_relabelFineOccupation e σ.val).trans (congrArg _ σ.property)⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro σ τ he
    apply Subtype.ext
    funext i
    exact e.symm.injective (congrFun (congrArg Subtype.val he) i)
  · intro τ
    let σ := e ∘ τ.val
    have hEq : e.symm ∘ σ = τ.val := funext fun i => e.symm_apply_apply (τ.val i)
    have hAlloc := clusterAssignmentAllocation_relabelFineOccupation e σ
    rw [hEq, τ.property] at hAlloc
    have hσ : clusterAssignmentAllocation σ = q := by
      apply Subtype.ext
      funext b
      have h := congrFun (congrArg Subtype.val hAlloc) (e.symm b)
      simpa only [relabelFineOccupation, Function.comp_apply, Equiv.apply_symm_apply] using h.symm
    exact ⟨⟨σ, hσ⟩, Subtype.ext hEq⟩

set_option maxHeartbeats 4900000 in
/-- The normalized physical representative of a true sector trial depends
on its electronic cell, hence is unchanged by renaming the fragments. -/
theorem normalizedOccupationRepresentative_relabelFineOccupation (e : α ≃ β) (c : β → Spatial)
    (q : ElectronAllocation β n) (σ : Fin n → β) (R : ℝ) (u : sobolevGraphClosure n) :
    (Real.sqrt (occupationAssignmentCellCount (relabelFineOccupation e q) : ℝ) : ℂ) •
      occupationAssignmentPhysicalComponent R (c ∘ e) (e.symm ∘ σ) (formEmbedding n u) =
    (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
      occupationAssignmentPhysicalComponent R c σ (formEmbedding n u) := by
  rw [occupationAssignmentCellCount_relabelFineOccupation]
  congr 1
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [occupationAssignmentPhysicalComponent_ae R (c ∘ e) (e.symm ∘ σ) (formEmbedding n u) s,
    occupationAssignmentPhysicalComponent_ae R c σ (formEmbedding n u) s] with x hx hy
  rw [hx, hy, clusterAssignmentCell_relabelFineOccupation]

end Isomerization
