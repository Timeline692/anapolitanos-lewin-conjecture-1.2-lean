import Isomerization.DecoupledDipoleTranslation
import Isomerization.FullProductOccupationIso
import Isomerization.ClosedJetIntegrals

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
/-- The coordinatewise displacement induced by changing the centres of
the electron's assigned fragments. -/
def assignmentCentreDisplacement (σ : Fin n → ι) (c c' : ι → Spatial) : Positions n :=
  fun i => c' (σ i) - c (σ i)

omit [Fintype ι] in
theorem mem_clusterAssignmentCell_sub_displacement (R : ℝ) (c c' : ι → Spatial)
    (σ : Fin n → ι) (x : Positions n) :
    x - assignmentCentreDisplacement σ c c' ∈ clusterAssignmentCell R c σ ↔
      x ∈ clusterAssignmentCell R c' σ := by
  have he (i : Fin n) :
      dist ((x - assignmentCentreDisplacement σ c c') i) (c (σ i)) = dist (x i) (c' (σ i)) := by
    rw [dist_eq_norm, dist_eq_norm]
    congr 1
    change x i - (c' (σ i) - c (σ i)) - c (σ i) = x i - c' (σ i)
    abel
  simp only [clusterAssignmentCell, mem_setOf_eq, he]

private theorem mass_shift_coordinates (d : Positions n) (v : Spinor n) :
    mass (fun s x => v s (x - d)) = mass v := by
  unfold mass
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun x => ‖v s x‖ ^ 2) (-d)

private theorem kineticEnergy_shift_coordinates (d : Positions n) (v : Spinor n) :
    kineticEnergy (fun s x => v s (x - d)) = kineticEnergy v := by
  unfold kineticEnergy electronKineticEnergy
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => ?_))
  simp only [sub_eq_add_neg, fderiv_comp_add_right]
  exact integral_add_right_eq_self
    (fun x => ∑ k, ‖fderiv ℝ (v s) x (coordinateDirection i k)‖ ^ 2) (-d)

private theorem occupationComponent_injective_on_supported {R : ℝ} (hR : 0 < R)
    {c : ι → Spatial} (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    Function.Injective (fun ψ : fermionCoreSupportedIn (clusterOccupationSector R c q) =>
      occupationAssignmentComponent R c σ ψ.val.val) := by
  intro ψ φ h
  let v := ψ - φ
  have h0 : occupationAssignmentComponent R c σ v.val.val = 0 := by
    funext s x
    have hx := congrFun (congrFun h s) x
    change _ • ψ.val.val s x = _ • φ.val.val s x at hx
    change _ • (ψ.val.val s x - φ.val.val s x) = 0
    rw [smul_sub, hx, sub_self]
  have hM := occupationAssignmentComponent_mass_eq hR hc q v.val v.property σ hσ
  have hK := occupationAssignmentComponent_kinetic_eq hR hc q v.val v.property σ hσ
  have hNorm : ‖formCoreGraph n v.val‖ ^ 2 = 0 := by
    rw [formCoreGraph_norm_sq, hM, hK, h0]
    simp [mass, kineticEnergy, electronKineticEnergy]
  have hv : formCoreGraph n v.val = 0 := norm_eq_zero.mp (by nlinarith only [hNorm, norm_nonneg (formCoreGraph n v.val)])
  apply Subtype.ext
  apply formCoreGraph_injective n
  exact sub_eq_zero.mp (by simpa only [v, Submodule.coe_sub, map_sub] using hv)

/-- Translate a correlated representative and reconstruct its exact
fermionic occupation state at any separated destination centres. -/
theorem exists_rigidOccupationCoreTransport {R : ℝ} (hR : 0 < R)
    {c c' : ι → Spatial} (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (ψ : fermionCoreSupportedIn (clusterOccupationSector R c q)) :
    ∃ φ : fermionCoreSupportedIn (clusterOccupationSector R c' q),
      occupationAssignmentComponent R c' σ φ.val.val =
        (fun s x => occupationAssignmentComponent R c σ ψ.val.val s
          (x - assignmentCentreDisplacement σ c c')) ∧
      mass φ.val.val = mass ψ.val.val ∧ kineticEnergy φ.val.val = kineticEnergy ψ.val.val := by
  let d := assignmentCentreDisplacement σ c c'
  let v := occupationAssignmentComponent R c σ ψ.val.val
  let w : Spinor n := fun s x => v s (x - d)
  have hv := occupationAssignmentComponent_smooth_compact R c σ ψ.val
  have hDiff : ∀ s, ContDiff ℝ ∞ (w s) ∧ HasCompactSupport (w s) := fun s =>
    ⟨(hv s).1.comp (contDiff_id.sub contDiff_const),
      (hv s).2.comp_homeomorph (Homeomorph.addRight (-d))⟩
  have hSupp (s : Spins n) (x : Positions n) (hx : w s x ≠ 0) :
      x ∈ clusterAssignmentCell R c' σ :=
    (mem_clusterAssignmentCell_sub_displacement R c c' σ x).mp
      (occupationAssignmentComponent_mem_cell hR hc q ψ.val.val ψ.property σ hx)
  have hAnti (p : Equiv.Perm (Fin n)) (hp : σ ∘ p = σ) (s : Spins n) (x : Positions n) :
      w (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * w s x := by
    have he : (x ∘ p) - d = (x - d) ∘ p := by
      funext i
      change x (p i) - d i = x (p i) - d (p i)
      have hpi : σ (p i) = σ i := congrFun hp i
      simp only [d, assignmentCentreDisplacement, hpi]
    change v (s ∘ p) ((x ∘ p) - d) = _
    rw [he]
    exact occupationAssignmentComponent_antisymmetric_of_preserves R c σ ψ.val p hp s (x - d)
  obtain ⟨φ, hφ, hRep⟩ :=
    exists_occupationAssignmentComponent_eq hR hc' q σ hσ w hDiff hSupp hAnti
  refine ⟨⟨φ, hφ⟩, hRep, ?_, ?_⟩
  · rw [occupationAssignmentComponent_mass_eq hR hc' q φ hφ σ hσ, hRep,
      occupationAssignmentComponent_mass_eq hR hc q ψ.val ψ.property σ hσ]
    exact congrArg ((occupationAssignmentCellCount q : ℝ) * ·) (mass_shift_coordinates d v)
  · rw [occupationAssignmentComponent_kinetic_eq hR hc' q φ hφ σ hσ, hRep,
      occupationAssignmentComponent_kinetic_eq hR hc q ψ.val ψ.property σ hσ]
    exact congrArg ((occupationAssignmentCellCount q : ℝ) * ·) (kineticEnergy_shift_coordinates d v)

section Transport

variable {R : ℝ} (hR : 0 < R) {c c' : ι → Spatial}
  (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
  (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)

local notation "C" u => fermionCoreSupportedIn (clusterOccupationSector R u q)
local notation "D" u => closedDirichletFormDomain (clusterOccupationSector R u q)

private def rigidOccupationCoreMap : (C c) →ₗ[ℂ] (C c') where
  toFun ψ := (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ ψ).choose
  map_add' ψ φ := by
    apply occupationComponent_injective_on_supported hR hc' q σ hσ
    let e (v : C c) := (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ v).choose
    change occupationAssignmentComponent R c' σ (e (ψ + φ)).val.val =
      occupationAssignmentComponent R c' σ (e ψ + e φ).val.val
    rw [(exists_rigidOccupationCoreTransport hR hc hc' q σ hσ (ψ + φ)).choose_spec.1]
    funext s x
    have hψ := congrFun (congrFun
      (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ ψ).choose_spec.1 s) x
    have hφ := congrFun (congrFun
      (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ φ).choose_spec.1 s) x
    change _ • (ψ.val.val s _ + φ.val.val s _) = _ • ((e ψ).val.val s x + (e φ).val.val s x)
    rw [smul_add, smul_add]
    exact congrArg₂ (· + ·) hψ.symm hφ.symm
  map_smul' a ψ := by
    apply occupationComponent_injective_on_supported hR hc' q σ hσ
    let e (v : C c) := (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ v).choose
    change occupationAssignmentComponent R c' σ (e (a • ψ)).val.val =
      occupationAssignmentComponent R c' σ (a • e ψ).val.val
    rw [(exists_rigidOccupationCoreTransport hR hc hc' q σ hσ (a • ψ)).choose_spec.1]
    funext s x
    have hψ := congrFun (congrFun
      (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ ψ).choose_spec.1 s) x
    change _ • (a • ψ.val.val s _) = _ • (a • (e ψ).val.val s x)
    rw [smul_comm _ a, smul_comm _ a]
    exact congrArg (a • ·) hψ.symm

private theorem rigidOccupationCoreMap_component (ψ : C c) :
    occupationAssignmentComponent R c' σ (rigidOccupationCoreMap hR hc hc' q σ hσ ψ).val.val =
      (fun s x => occupationAssignmentComponent R c σ ψ.val.val s
        (x - assignmentCentreDisplacement σ c c')) :=
  (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ ψ).choose_spec.1

private theorem rigidOccupationCoreMap_surjective :
    Function.Surjective (rigidOccupationCoreMap hR hc hc' q σ hσ) := by
  intro φ
  let ψ := rigidOccupationCoreMap hR hc' hc q σ hσ φ
  refine ⟨ψ, occupationComponent_injective_on_supported hR hc' q σ hσ ?_⟩
  change occupationAssignmentComponent R c' σ (rigidOccupationCoreMap hR hc hc' q σ hσ ψ).val.val =
    occupationAssignmentComponent R c' σ φ.val.val
  rw [rigidOccupationCoreMap_component]
  dsimp only [ψ]
  rw [rigidOccupationCoreMap_component]
  funext s x
  have he : x - assignmentCentreDisplacement σ c c' - assignmentCentreDisplacement σ c' c = x := by
    funext i
    change x i - (c' (σ i) - c (σ i)) - (c (σ i) - c' (σ i)) = x i
    abel
  dsimp only
  rw [he]

open private supportedCoreToClosure supportedCoreToClosure_denseRange
  from Isomerization.FullProductOccupationIso in
private def rigidOccupationCoreToClosed (u : ι → Spatial) : (C u) →ₗ[ℂ] (D u) :=
  supportedCoreToClosure (formCoreToClosure n) _

open private supportedCoreToClosure_denseRange from Isomerization.FullProductOccupationIso in
private theorem rigidOccupationCoreToClosed_denseRange (u : ι → Spatial) :
    DenseRange (rigidOccupationCoreToClosed (R := R) q u) :=
  supportedCoreToClosure_denseRange (formCoreToClosure n) _

open private exists_denseCore_isometryEquiv from Isomerization.FullProductOccupationIso in
set_option maxHeartbeats 2000000 in
private theorem exists_rigidOccupationClosedLinearIsometry :
    ∃ E : (D c) ≃ₗᵢ[ℂ] (D c'), ∀ ψ : C c,
      E (rigidOccupationCoreToClosed q c ψ) =
        rigidOccupationCoreToClosed q c' (rigidOccupationCoreMap hR hc hc' q σ hσ ψ) := by
  letI : CompleteSpace (D c) := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  letI : CompleteSpace (D c') := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  have hInj : Function.Injective (rigidOccupationCoreToClosed (R := R) q c) := by
    intro ψ φ h
    apply Subtype.ext
    apply formCoreGraph_injective n
    exact congrArg (fun u : D c => u.val.val) h
  refine exists_denseCore_isometryEquiv (rigidOccupationCoreToClosed q c)
    (rigidOccupationCoreToClosed q c') hInj
    (rigidOccupationCoreToClosed_denseRange q c) (rigidOccupationCoreToClosed_denseRange q c')
    (rigidOccupationCoreMap hR hc hc' q σ hσ) (rigidOccupationCoreMap_surjective hR hc hc' q σ hσ) ?_
  intro ψ
  have h := (exists_rigidOccupationCoreTransport hR hc hc' q σ hσ ψ).choose_spec
  let φ := rigidOccupationCoreMap hR hc hc' q σ hσ ψ
  change ‖formCoreGraph n φ.val‖ = ‖formCoreGraph n ψ.val‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formCoreGraph_norm_sq, formCoreGraph_norm_sq]
  exact congrArg₂ (· + ·) h.2.1 h.2.2

/-- Arbitrary separated-centre changes preserve the entire closed graph,
including correlation and the imposed fermionic occupation sector. -/
def rigidOccupationClosedTransport : (D c) ≃ₗᵢ[ℂ] (D c') :=
  (exists_rigidOccupationClosedLinearIsometry hR hc hc' q σ hσ).choose

private theorem rigidOccupationClosedTransport_core (ψ : C c) :
    rigidOccupationClosedTransport hR hc hc' q σ hσ (rigidOccupationCoreToClosed q c ψ) =
      rigidOccupationCoreToClosed q c' (rigidOccupationCoreMap hR hc hc' q σ hσ ψ) :=
  (exists_rigidOccupationClosedLinearIsometry hR hc hc' q σ hσ).choose_spec ψ

open private measurePreserving_translateElectronPositions from Isomerization.DecoupledDipoleTranslation in
set_option maxHeartbeats 2000000 in
/-- The assignment spinor is transported by the exact
coordinate displacement, with no distortion of the underlying measure. -/
theorem rigidOccupationClosedTransport_representative (u : D c) :
    occupationAssignmentPhysicalComponent R c' σ
      (formEmbedding n (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val) =
    translateAmbientSpinor (assignmentCentreDisplacement σ c c')
      (occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val)) := by
  let T := rigidOccupationClosedTransport hR hc hc' q σ hσ
  let d := assignmentCentreDisplacement σ c c'
  let P (u : ι → Spatial) := (occupationAssignmentPhysicalComponent R u σ).comp (formEmbedding n)
  change P c' (T u).val = translateAmbientSpinor d (P c u.val)
  refine (rigidOccupationCoreToClosed_denseRange q c).induction_on u
    (isClosed_eq ((P c').continuous.comp (continuous_subtype_val.comp T.continuous))
      ((translateAmbientSpinor d).continuous.comp ((P c).continuous.comp continuous_subtype_val))) ?_
  intro ψ
  rw [show T (rigidOccupationCoreToClosed q c ψ) =
    rigidOccupationCoreToClosed q c' (rigidOccupationCoreMap hR hc hc' q σ hσ ψ)
    from rigidOccupationClosedTransport_core hR hc hc' q σ hσ ψ]
  let φ := rigidOccupationCoreMap hR hc hc' q σ hσ ψ
  change occupationAssignmentPhysicalComponent R c' σ (formEmbedding n (formCoreToClosure n φ.val)) =
    translateAmbientSpinor d (occupationAssignmentPhysicalComponent R c σ
      (formEmbedding n (formCoreToClosure n ψ.val)))
  rw [occupationAssignmentPhysicalComponent_core hR hc' q φ.val φ.property σ,
    occupationAssignmentPhysicalComponent_core hR hc q ψ.val ψ.property σ]
  let v := occupationAssignmentComponent R c σ ψ.val.val
  let f := smoothSpinorAmbientL2 v (occupationAssignmentComponent_smooth_compact R c σ ψ.val)
  apply fermionAmbientL2_eq_of_same_spinor_ae
    (ψ := fun s x => v s (x - d))
  · intro s
    exact (smoothSpinorAmbientL2_ae _ (occupationAssignmentComponent_smooth_compact R c' σ φ.val) s).trans
      (.of_forall fun x => congrFun (congrFun (rigidOccupationCoreMap_component hR hc hc' q σ hσ ψ) s) x)
  · intro s
    exact (translateAmbientSpinor_ae d f s).trans
      ((measurePreserving_translateElectronPositions d).quasiMeasurePreserving.ae
        (smoothSpinorAmbientL2_ae v (occupationAssignmentComponent_smooth_compact R c σ ψ.val) s))

set_option maxHeartbeats 2000000 in
/-- Closed mass and the integrated squared weak derivatives are preserved. -/
theorem rigidOccupationClosedTransport_mass_and_kinetic (u : D c) :
    let v := (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val
    closedMass v = closedMass u.val ∧
      (∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, ‖v.val (s, some (i, j)) x‖ ^ 2) =
      ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, ‖u.val.val (s, some (i, j)) x‖ ^ 2 := by
  intro v
  have h₀ := closedOccupationAssignment_mass_factor hR hc q σ hσ u.property
  have h₁ := closedOccupationAssignment_mass_factor hR hc' q σ hσ
    (rigidOccupationClosedTransport hR hc hc' q σ hσ u).property
  rw [rigidOccupationClosedTransport_representative hR hc hc' q σ hσ u,
    LinearIsometryEquiv.norm_map, h₀] at h₁
  have hm : closedMass v = closedMass u.val := h₁.symm
  refine ⟨hm, ?_⟩
  have hNorm : ‖v‖ = ‖u.val‖ := (rigidOccupationClosedTransport hR hc hc' q σ hσ).norm_map u
  have hNormSq : ‖v‖ ^ (2 : ℕ) = ‖u.val‖ ^ (2 : ℕ) :=
    congrArg (fun t : ℝ => t ^ (2 : ℕ)) hNorm
  rw [closedGraph_norm_sq_eq_mass_add_derivative_integrals,
    closedGraph_norm_sq_eq_mass_add_derivative_integrals, hm] at hNormSq
  exact add_left_cancel hNormSq

set_option maxHeartbeats 2000000 in
/-- Any multiplication expectation in the representative is transported by
the same coordinate change. This also applies to the correlated Coulomb
cross terms before performing the fermionic sum over assignments. -/
theorem rigidOccupationClosedTransport_weightedRepresentative
    (u : D c) (V : Positions n → ℝ) :
    let d := assignmentCentreDisplacement σ c c'
    let A := occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val)
    let A' := occupationAssignmentPhysicalComponent R c' σ
      (formEmbedding n (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val)
    (∑ s : Spins n, ∫ x, V x * ‖A' s x‖ ^ 2) =
      ∑ s : Spins n, ∫ x, V (x + d) * ‖A s x‖ ^ 2 := by
  intro d A A'
  have hA : A' = translateAmbientSpinor d A :=
    rigidOccupationClosedTransport_representative hR hc hc' q σ hσ u
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∫ x, V x * ‖A s (x - d)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [translateAmbientSpinor_ae d A s] with x hx
      change translateAmbientSpinor d A s x = A s (x - d) at hx
      rw [hA, hx]
    _ = _ := by
      have h := integral_add_right_eq_self (μ := (volume : Measure (Positions n)))
        (fun x => V (x + d) * ‖A s x‖ ^ 2) (-d)
      simpa only [← sub_eq_add_neg, sub_add_cancel] using h

end Transport

end Isomerization
