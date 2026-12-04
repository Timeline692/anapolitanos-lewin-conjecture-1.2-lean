import Isomerization.OccupationAssignmentReduction
import Isomerization.FermionBoundedMultiplier
import Isomerization.PhysicalFragmentProductGap

open MeasureTheory Set Filter
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private def assignmentCellIndicator (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) : Positions n → ℝ :=
  (clusterAssignmentCell R c σ).indicator (fun _ => 1)

omit [Fintype ι] in
private theorem assignmentCellIndicator_measurable (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) :
    Measurable (assignmentCellIndicator R c σ) :=
  measurable_const.indicator (clusterAssignmentCell_isOpen R c σ).measurableSet

omit [Fintype ι] in
private theorem assignmentCellIndicator_bound (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (x : Positions n) :
    ‖assignmentCellIndicator R c σ x‖ ≤ 1 := by
  classical
  by_cases hx : x ∈ clusterAssignmentCell R c σ <;> simp [assignmentCellIndicator, hx]

/-- Restrict a physical wavefunction to one labeled assignment cell and
represent the result in the ambient spin Hilbert space. -/
def occupationAssignmentPhysicalComponent (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) :
    FermionHilbertL2 n →L[ℂ] FermionAmbientL2 n :=
  (ambientBoundedMultiplier (assignmentCellIndicator R c σ)
    (assignmentCellIndicator_measurable R c σ).aestronglyMeasurable (assignmentCellIndicator_bound R c σ)).comp
    (fermionL2Submodule n).subtypeL

omit [Fintype ι] in
theorem occupationAssignmentPhysicalComponent_ae (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (f : FermionHilbertL2 n) (s : Spins n) :
    (occupationAssignmentPhysicalComponent R c σ f s : Positions n → ℂ) =ᵐ[volume]
      (clusterAssignmentCell R c σ).indicator (f.val s : Positions n → ℂ) := by
  refine (ambientBoundedMultiplier_ae _ _ _ f.val s).trans (.of_forall fun x => ?_)
  classical
  by_cases hx : x ∈ clusterAssignmentCell R c σ <;> simp [assignmentCellIndicator, hx]

theorem occupationAssignmentPhysicalComponent_core {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (ψ : FermionFormCore n) (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) :
    occupationAssignmentPhysicalComponent R c σ (formEmbedding n (formCoreToClosure n ψ)) =
      smoothSpinorAmbientL2 (occupationAssignmentComponent R c σ ψ.val)
        (occupationAssignmentComponent_smooth_compact R c σ ψ) := by
  rw [formEmbedding_core]
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [occupationAssignmentPhysicalComponent_ae R c σ (fermionCoreToL2 n ψ) s,
    fermionCoreToL2_coe ψ s, smoothSpinorAmbientL2_ae _ (occupationAssignmentComponent_smooth_compact R c σ ψ) s]
    with x hx hψx hv
  rw [hx, hv, occupationAssignmentComponent_eq_restriction hR hsep q ψ.val hψ σ]
  classical
  by_cases h : x ∈ clusterAssignmentCell R c σ <;> simp [restrictSpinorToSector, h, hψx]

/-- The mass in one labeled assignment is the same fraction of the full
mass on the closed occupation domain as on its smooth fermionic core. -/
theorem closedOccupationAssignment_mass_factor {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    (occupationAssignmentCellCount q : ℝ) *
      ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u)‖ ^ 2 = closedMass u := by
  let C := (occupationAssignmentPhysicalComponent R c σ).comp (formEmbedding n)
  let N : ℝ := occupationAssignmentCellCount q
  have hClosed : IsClosed {u : sobolevGraphClosure n | N * ‖C u‖ ^ 2 = closedMass u} :=
    isClosed_eq (continuous_const.mul ((continuous_norm.comp C.continuous).pow 2)) (continuous_closedMass n)
  have hu' : u ∈ closure (formCoreToClosure n '' {ψ : FermionFormCore n |
      ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q}) :=
    (closedDirichletFormDomain_carrier (clusterOccupationSector R c q)).le hu
  refine closure_minimal ?_ hClosed hu'
  rintro _ ⟨ψ, hψ, rfl⟩
  change N * ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n (formCoreToClosure n ψ))‖ ^ 2 =
    closedMass (formCoreToClosure n ψ)
  rw [occupationAssignmentPhysicalComponent_core hR hsep q ψ hψ σ, smoothSpinorAmbientL2_norm_sq, closedMass_core]
  exact (occupationAssignmentComponent_mass_eq hR hsep q ψ hψ σ hσ).symm

/-- The normalized product-space representative of a state in the closed
occupation domain. The normalization accounts for all labeled assignments. -/
def occupationRepresentativeProductMap (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (S : Finset (Fin n)) :
    sobolevGraphClosure n →L[ℂ]
      Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) :=
  (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
    (spinorL2ClusterSplit S).toContinuousLinearMap.comp
      ((occupationAssignmentPhysicalComponent R c σ).comp (formEmbedding n))

theorem occupationRepresentativeProductMap_norm_sq {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    ‖occupationRepresentativeProductMap R c q σ S u‖ ^ 2 = closedMass u := by
  simp only [occupationRepresentativeProductMap, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, norm_smul, LinearIsometry.norm_map,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact closedOccupationAssignment_mass_factor hR hsep q σ hσ hu

theorem occupationRepresentativeProductMap_core {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (ψ : FermionFormCore n) (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (S : Finset (Fin n)) :
    occupationRepresentativeProductMap R c q σ S (formCoreToClosure n ψ) =
      (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
        smoothSpinorProductL2 S (occupationAssignmentComponent R c σ ψ.val)
          (occupationAssignmentComponent_smooth_compact R c σ ψ) := by
  simp only [occupationRepresentativeProductMap, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, occupationAssignmentPhysicalComponent_core hR hsep q ψ hψ σ,
    smoothSpinorProductL2]

end Isomerization
