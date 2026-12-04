import Isomerization.FullProductMultipliers
import Isomerization.OccupationRepresentativeL2
import Mathlib.Analysis.Normed.Operator.Completeness

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem preserves_split_iff_preserves_assignment (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false) (p : Equiv.Perm (Fin n)) :
    (∀ i, p i ∈ S ↔ i ∈ S) ↔ σ ∘ p = σ := by
  have hm (i : Fin n) : i ∈ S ↔ σ i = false := by simp [hS]
  constructor
  · intro h
    funext i
    have hi := h i
    simp only [hm] at hi
    change σ (p i) = σ i
    cases h₁ : σ (p i) <;> cases h₂ : σ i <;> simp_all
  · intro h i
    have he : σ (p i) = σ i := congrFun h i
    simp only [hm, he]

section Restriction

variable {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
  (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (q : ElectronAllocation Bool n) (σ : Fin n → Bool)
  (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)

local notation "OC" => fermionCoreSupportedIn (clusterOccupationSector R c q)
local notation "PC" => fullProductCoreSupportedIn S (clusterAssignmentCell R c σ)

private def occupationAssignmentCoreRestrictionRaw : OC →ₗ[ℂ] PC where
  toFun ψ := ⟨⟨occupationAssignmentComponent R c σ ψ.val.val,
    (fun p hp => occupationAssignmentComponent_antisymmetric_of_preserves R c σ ψ.val p
      ((preserves_split_iff_preserves_assignment σ S hS p).mp hp)),
    occupationAssignmentComponent_smooth_compact R c σ ψ.val⟩,
    fun _ _ hx => occupationAssignmentComponent_mem_cell hR hFour q ψ.val.val ψ.property σ hx⟩
  map_add' ψ φ := by
    apply Subtype.ext
    apply Subtype.ext
    funext s x
    exact smul_add _ _ _
  map_smul' a ψ := by
    apply Subtype.ext
    apply Subtype.ext
    funext s x
    exact smul_comm (electronProductPartition (multiBallPartition R c) (some ∘ σ) x) a (ψ.val.val s x)

/-- Restriction to the representative assignment, normalized by the square
root of the number of equivalent cells. -/
def occupationAssignmentCoreRestriction : OC →ₗ[ℂ] PC :=
  (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
    occupationAssignmentCoreRestrictionRaw hR hFour q σ S hS

theorem occupationAssignmentCoreRestriction_val (ψ : OC) :
    (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ).val.val =
      (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
        occupationAssignmentComponent R c σ ψ.val.val := rfl

theorem occupationAssignmentCoreRestriction_graph_norm (hσ : clusterAssignmentAllocation σ = q)
    (ψ : OC) :
    ‖fullProductCoreGraph S (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ).val‖ =
      ‖formCoreGraph n ψ.val‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let v := (occupationAssignmentCoreRestrictionRaw hR hFour q σ S hS ψ).val
  let N : ℝ := occupationAssignmentCellCount q
  change ‖fullProductCoreGraph S ((Real.sqrt N : ℂ) • v)‖ ^ 2 = _
  rw [map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _), fullProductCoreGraph_norm_sq, formCoreGraph_norm_sq]
  change N * (mass (occupationAssignmentComponent R c σ ψ.val.val) +
      kineticEnergy (occupationAssignmentComponent R c σ ψ.val.val)) =
    mass ψ.val.val + kineticEnergy ψ.val.val
  rw [occupationAssignmentComponent_mass_eq hR hFour q ψ.val ψ.property σ hσ,
    occupationAssignmentComponent_kinetic_eq hR hFour q ψ.val ψ.property σ hσ, mul_add]

private theorem occupationAssignmentCoreRestriction_surjective (hσ : clusterAssignmentAllocation σ = q) :
    Function.Surjective (occupationAssignmentCoreRestriction hR hFour q σ S hS) := by
  intro v
  obtain ⟨ψ, hψ, hcomp⟩ := exists_occupationAssignmentComponent_eq hR hFour q σ hσ v.val.val
    v.val.property.2 v.property
    (fun p hp => v.val.property.1 p ((preserves_split_iff_preserves_assignment σ S hS p).mpr hp))
  let ψ' : OC := ⟨ψ, hψ⟩
  let b : ℂ := (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ))).ne'
  have hv : occupationAssignmentCoreRestrictionRaw hR hFour q σ S hS ψ' = v :=
    Subtype.ext (Subtype.ext hcomp)
  refine ⟨b⁻¹ • ψ', ?_⟩
  rw [map_smul]
  change b⁻¹ • (b • occupationAssignmentCoreRestrictionRaw hR hFour q σ S hS ψ') = v
  rw [smul_smul, inv_mul_cancel₀ hb, one_smul, hv]

end Restriction

section DenseExtension

variable {C₁ C₂ E₁ E₂ : Type*}
  [AddCommMonoid C₁] [Module ℂ C₁] [AddCommMonoid C₂] [Module ℂ C₂]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]

private theorem exists_denseCore_isometryEquiv
    (j₁ : C₁ →ₗ[ℂ] E₁) (j₂ : C₂ →ₗ[ℂ] E₂)
    (h₁ : Function.Injective j₁) (hd₁ : DenseRange j₁) (hd₂ : DenseRange j₂)
    (e : C₁ →ₗ[ℂ] C₂) (heSurj : Function.Surjective e)
    (he : ∀ x, ‖j₂ (e x)‖ = ‖j₁ x‖) :
    ∃ U : E₁ ≃ₗᵢ[ℂ] E₂, ∀ x, U (j₁ x) = j₂ (e x) := by
  let W := LinearMap.range j₁
  let J := Submodule.subtypeL W
  let r := LinearEquiv.ofInjective j₁ h₁
  have hJ : Isometry J := fun _ _ => rfl
  have hDense : DenseRange J := by
    intro u
    apply closure_mono _ (hd₁ u)
    rintro _ ⟨x, rfl⟩
    exact ⟨r x, rfl⟩
  let B := ((j₂.comp e).comp r.symm.toLinearMap).mkContinuous 1 fun w => by
    change ‖j₂ (e (r.symm w))‖ ≤ 1 * ‖w.val‖
    rw [he, one_mul]
    change ‖(r (r.symm w)).val‖ ≤ ‖w.val‖
    rw [LinearEquiv.apply_symm_apply]
  let L := B.extend J hDense hJ.isUniformInducing
  have hL (x : C₁) : L (j₁ x) = j₂ (e x) := by
    change B.extend J hDense hJ.isUniformInducing (J (r x)) = _
    rw [ContinuousLinearMap.extend_eq]
    change j₂ (e (r.symm (r x))) = _
    rw [LinearEquiv.symm_apply_apply]
  let T : E₁ →ₗᵢ[ℂ] E₂ :=
    { toLinearMap := L.toLinearMap
      norm_map' := fun u => by
        change ‖L u‖ = ‖u‖
        refine hd₁.induction_on u (isClosed_eq L.continuous.norm continuous_norm) fun x => ?_
        rw [hL, he] }
  have hSurj : Function.Surjective T := by
    intro y
    have hClosed : IsClosed (range T) := T.isometry.isUniformInducing.isComplete_range.isClosed
    have hSub : range j₂ ⊆ range T := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := heSurj x
      exact ⟨j₁ y, hL y⟩
    have hm := closure_mono hSub (hd₂ y)
    rwa [hClosed.closure_eq] at hm
  exact ⟨LinearIsometryEquiv.ofSurjective T hSurj, hL⟩

end DenseExtension

section SupportedInclusion

variable {C E : Type*} [AddCommGroup C] [Module ℂ C]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def supportedCoreToClosure (j : C →ₗ[ℂ] E) (A : Submodule ℂ C) :
    A →ₗ[ℂ] (A.map j).topologicalClosure :=
  (j.comp A.subtype).codRestrict (A.map j).topologicalClosure
    (fun x => Submodule.le_topologicalClosure _ ⟨x.val, x.property, rfl⟩)

private theorem supportedCoreToClosure_denseRange (j : C →ₗ[ℂ] E) (A : Submodule ℂ C) :
    DenseRange (supportedCoreToClosure j A) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  have he : range (Subtype.val ∘ supportedCoreToClosure j A) = (A.map j : Set E) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [he]
  exact u.property

end SupportedInclusion

def occupationSupportedCoreToClosed (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n) :
    fermionCoreSupportedIn (clusterOccupationSector R c q) →ₗ[ℂ]
      closedDirichletFormDomain (clusterOccupationSector R c q) :=
  supportedCoreToClosure (formCoreToClosure n) _

def fullProductSupportedCoreToClosed (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    fullProductCoreSupportedIn S Ω →ₗ[ℂ] fullProductDirichletFormDomain S Ω :=
  supportedCoreToClosure (fullProductCoreToClosure S) _

@[simp] theorem occupationSupportedCoreToClosed_val (R : ℝ) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (ψ : fermionCoreSupportedIn (clusterOccupationSector R c q)) :
    (occupationSupportedCoreToClosed R c q ψ).val = formCoreToClosure n ψ.val := rfl

@[simp] theorem fullProductSupportedCoreToClosed_val (S : Finset (Fin n)) (Ω : Set (Positions n))
    (ψ : fullProductCoreSupportedIn S Ω) :
    (fullProductSupportedCoreToClosed S Ω ψ).val = fullProductCoreToClosure S ψ.val := rfl

theorem occupationSupportedCoreToClosed_denseRange (R : ℝ) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) : DenseRange (occupationSupportedCoreToClosed R c q) :=
  supportedCoreToClosure_denseRange (formCoreToClosure n) _

theorem fullProductSupportedCoreToClosed_denseRange (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    DenseRange (fullProductSupportedCoreToClosed S Ω) :=
  supportedCoreToClosure_denseRange (fullProductCoreToClosure S) _

private theorem occupationSupportedCoreToClosed_injective (R : ℝ) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) : Function.Injective (occupationSupportedCoreToClosed R c q) := by
  intro ψ φ h
  apply Subtype.ext
  apply formCoreGraph_injective n
  exact congrArg (fun u : closedDirichletFormDomain (clusterOccupationSector R c q) => u.val.val) h

section Equivalence

variable {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
  (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
  (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)

local notation "OC" => fermionCoreSupportedIn (clusterOccupationSector R c q)
local notation "OD" => closedDirichletFormDomain (clusterOccupationSector R c q)
local notation "PC" => fullProductCoreSupportedIn S (clusterAssignmentCell R c σ)
local notation "PD" => fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)

include hσ in
set_option maxHeartbeats 800000 in
private theorem occupationAssignmentCoreRestriction_closed_norm (ψ : OC) :
    ‖fullProductSupportedCoreToClosed S (clusterAssignmentCell R c σ)
      (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ)‖ =
      ‖occupationSupportedCoreToClosed R c q ψ‖ := by
  change ‖fullProductCoreGraph S (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ).val‖ =
    ‖formCoreGraph n ψ.val‖
  exact occupationAssignmentCoreRestriction_graph_norm hR hFour q σ S hS hσ ψ

include hσ in
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem exists_occupationAssignmentGraphEquiv :
    ∃ E : OD ≃ₗᵢ[ℂ] PD, ∀ ψ : OC, E (occupationSupportedCoreToClosed R c q ψ) =
      fullProductSupportedCoreToClosed S (clusterAssignmentCell R c σ)
        (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ) := by
  letI : CompleteSpace OD := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  letI : CompleteSpace PD := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  exact exists_denseCore_isometryEquiv (C₁ := OC) (C₂ := PC) (E₁ := OD) (E₂ := PD)
    (occupationSupportedCoreToClosed R c q) (fullProductSupportedCoreToClosed S (clusterAssignmentCell R c σ))
    (occupationSupportedCoreToClosed_injective R c q) (occupationSupportedCoreToClosed_denseRange R c q)
    (fullProductSupportedCoreToClosed_denseRange S (clusterAssignmentCell R c σ))
    (occupationAssignmentCoreRestriction hR hFour q σ S hS)
    (occupationAssignmentCoreRestriction_surjective hR hFour q σ S hS hσ)
    (occupationAssignmentCoreRestriction_closed_norm hR hFour q σ hσ S hS)

/-- Restriction of the closed global occupation sector is an isometric
equivalence onto the closed block-antisymmetric assignment cell. -/
def occupationAssignmentGraphEquiv : OD ≃ₗᵢ[ℂ] PD :=
  (exists_occupationAssignmentGraphEquiv hR hFour q σ hσ S hS).choose

theorem occupationAssignmentGraphEquiv_core (ψ : OC) :
    occupationAssignmentGraphEquiv hR hFour q σ hσ S hS (occupationSupportedCoreToClosed R c q ψ) =
      fullProductSupportedCoreToClosed S (clusterAssignmentCell R c σ)
        (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ) :=
  (exists_occupationAssignmentGraphEquiv hR hFour q σ hσ S hS).choose_spec ψ

set_option maxHeartbeats 2000000 in
/-- Graph restriction gives the exact normalized product representative in
physical spin-position L². -/
theorem occupationAssignmentGraphEquiv_representative (u : OD) :
    spinorL2ClusterSplit S (fullProductAmbientEmbedding S
      (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS u).val) =
    occupationRepresentativeProductMap R c q σ S u.val := by
  let E := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let L := (spinorL2ClusterSplit S).toContinuousLinearMap.comp
    ((fullProductAmbientEmbedding S).comp (Submodule.subtypeL PD))
  let J := (occupationRepresentativeProductMap R c q σ S).comp (Submodule.subtypeL OD)
  change L (E u) = J u
  refine (occupationSupportedCoreToClosed_denseRange R c q).induction_on u
    (isClosed_eq (L.continuous.comp E.continuous) J.continuous) ?_
  intro ψ
  change spinorL2ClusterSplit S (fullProductAmbientEmbedding S
    (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS (occupationSupportedCoreToClosed R c q ψ)).val) =
      occupationRepresentativeProductMap R c q σ S (occupationSupportedCoreToClosed R c q ψ).val
  rw [occupationAssignmentGraphEquiv_core, fullProductSupportedCoreToClosed_val, occupationSupportedCoreToClosed_val]
  change spinorL2ClusterSplit S (fullProductAmbientEmbedding S (fullProductCoreToClosure S
    ((Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
      (occupationAssignmentCoreRestrictionRaw hR hFour q σ S hS ψ).val))) = _
  rw [map_smul, map_smul, map_smul, fullProductAmbientEmbedding_core,
    occupationRepresentativeProductMap_core hR hFour q ψ.val ψ.property σ S]
  rfl

theorem occupationAssignmentGraphEquiv_symm_representative (u : PD) :
    occupationRepresentativeProductMap R c q σ S
      ((occupationAssignmentGraphEquiv hR hFour q σ hσ S hS).symm u).val =
    spinorL2ClusterSplit S (fullProductAmbientEmbedding S u.val) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS
      ((occupationAssignmentGraphEquiv hR hFour q σ hσ S hS).symm u)).symm

end Equivalence

end Isomerization
