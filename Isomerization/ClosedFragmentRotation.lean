import Isomerization.ClosedExteriorGap
import Isomerization.FragmentRotation

open MeasureTheory
open scoped ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Orthogonal pullback on the smooth, compactly supported fermionic core. -/
def rotateFermionCore (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FermionFormCore n →ₗ[ℂ] FermionFormCore n where
  toFun ψ := ⟨rotateSpinor U ψ.val,
    rotateSpinor_antisymmetric U ψ.property.1, rotateSpinor_smooth U ψ.property.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem rotateFermionCore_val (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    (rotateFermionCore n U ψ).val = rotateSpinor U ψ.val := rfl

private theorem rotateFermionCore_symm_rotate (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    rotateFermionCore n U.symm (rotateFermionCore n U ψ) = ψ :=
  Subtype.ext (rotateSpinor_symm_rotate U ψ.val)

private theorem rotateFermionCore_graph_norm (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    ‖formCoreGraph n (rotateFermionCore n U ψ)‖ = ‖formCoreGraph n ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [formCoreGraph_norm_sq, formCoreGraph_norm_sq, rotateFermionCore_val,
    mass_rotateSpinor, kineticEnergy_rotateSpinor U (fun s => (ψ.property.2 s).1)]

private def rotationCoreGraphEquiv (n : ℕ) : FermionFormCore n ≃ₗ[ℂ] CoreGraphRange n :=
  LinearEquiv.ofInjective (formCoreGraph n) (formCoreGraph_injective n)

private def rotationGraphInclusion (n : ℕ) : CoreGraphRange n →L[ℂ] sobolevGraphClosure n :=
  (Submodule.inclusion (LinearMap.range (formCoreGraph n)).le_topologicalClosure).mkContinuous 1
    (fun x => by change ‖x.val‖ ≤ 1 * ‖x.val‖; rw [one_mul])

private theorem rotationGraphInclusion_isometry (n : ℕ) :
    Isometry (rotationGraphInclusion n) := fun _ _ => rfl

private theorem rotationGraphInclusion_dense (n : ℕ) : DenseRange (rotationGraphInclusion n) := by
  intro u
  apply closure_mono _ (formCoreToClosure_denseRange n u)
  rintro _ ⟨ψ, rfl⟩
  exact ⟨rotationCoreGraphEquiv n ψ, rfl⟩

private def rotateGraphCore (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    CoreGraphRange n →L[ℂ] sobolevGraphClosure n :=
  (((formCoreToClosure n).comp (rotateFermionCore n U)).comp
    (rotationCoreGraphEquiv n).symm.toLinearMap).mkContinuous 1 fun x => by
      let ψ := (rotationCoreGraphEquiv n).symm x
      change ‖formCoreGraph n (rotateFermionCore n U ψ)‖ ≤ 1 * ‖x.val‖
      rw [rotateFermionCore_graph_norm, one_mul]
      change ‖(rotationCoreGraphEquiv n ψ).val‖ ≤ ‖x.val‖
      rw [LinearEquiv.apply_symm_apply]

private def rotateClosedFormMap (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n :=
  (rotateGraphCore n U).extend (rotationGraphInclusion n) (rotationGraphInclusion_dense n)
    (rotationGraphInclusion_isometry n).isUniformInducing

private theorem rotateClosedFormMap_core (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    rotateClosedFormMap n U (formCoreToClosure n ψ) = formCoreToClosure n (rotateFermionCore n U ψ) := by
  change rotateClosedFormMap n U (rotationGraphInclusion n (rotationCoreGraphEquiv n ψ)) = _
  rw [rotateClosedFormMap, ContinuousLinearMap.extend_eq]
  change formCoreToClosure n (rotateFermionCore n U
    ((rotationCoreGraphEquiv n).symm (rotationCoreGraphEquiv n ψ))) = _
  rw [LinearEquiv.symm_apply_apply]

private def rotateClosedFormIsometry (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    sobolevGraphClosure n →ₗᵢ[ℂ] sobolevGraphClosure n where
  toLinearMap := (rotateClosedFormMap n U).toLinearMap
  norm_map' u := by
    change ‖rotateClosedFormMap n U u‖ = ‖u‖
    refine (formCoreToClosure_denseRange n).induction_on u
      (isClosed_eq (rotateClosedFormMap n U).continuous.norm continuous_norm) ?_
    intro ψ
    rw [rotateClosedFormMap_core]
    exact rotateFermionCore_graph_norm U ψ

private theorem rotateClosedFormIsometry_symm_rotate (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) :
    rotateClosedFormIsometry n U.symm (rotateClosedFormIsometry n U u) = u := by
  change rotateClosedFormMap n U.symm (rotateClosedFormMap n U u) = u
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq ((rotateClosedFormMap n U.symm).continuous.comp (rotateClosedFormMap n U).continuous)
      continuous_id) ?_
  intro ψ
  rw [rotateClosedFormMap_core, rotateClosedFormMap_core, rotateFermionCore_symm_rotate]

/-- The closed Sobolev graph undergoes the isometric extension of smooth pullback. -/
def rotateClosedForm (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    sobolevGraphClosure n ≃ₗᵢ[ℂ] sobolevGraphClosure n :=
  LinearIsometryEquiv.ofSurjective (rotateClosedFormIsometry n U) fun u =>
    ⟨rotateClosedFormIsometry n U.symm u, by
      simpa only [LinearIsometryEquiv.symm_symm] using rotateClosedFormIsometry_symm_rotate n U.symm u⟩

theorem rotateClosedForm_core (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    rotateClosedForm n U (formCoreToClosure n ψ) = formCoreToClosure n (rotateFermionCore n U ψ) :=
  rotateClosedFormMap_core U ψ

theorem rotateClosedForm_symm_rotate (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) : rotateClosedForm n U.symm (rotateClosedForm n U u) = u :=
  rotateClosedFormIsometry_symm_rotate n U u

private def rotateComponentL2 (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) : SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_rotatePositions n U.symm)

private theorem rotateComponentL2_ae (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : SpinorL2 n) :
    (rotateComponentL2 n U u : Positions n → ℂ) =ᵐ[volume] fun x => u (rotatePositions n U.symm x) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_rotatePositions n U.symm)

private theorem rotateComponentL2_symm_rotate (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : SpinorL2 n) :
    rotateComponentL2 n U.symm (rotateComponentL2 n U u) = u := by
  apply Lp.ext
  filter_upwards [rotateComponentL2_ae n U.symm (rotateComponentL2 n U u),
    (measurePreserving_rotatePositions n U).quasiMeasurePreserving.ae (rotateComponentL2_ae n U u)]
      with x hx hy
  change rotateComponentL2 n U.symm (rotateComponentL2 n U u) x = u x
  rw [hx]
  simp only [LinearIsometryEquiv.symm_symm]
  rw [show rotateComponentL2 n U u (rotatePositions n U x) =
    u (rotatePositions n U.symm (rotatePositions n U x)) from hy]
  apply congrArg u
  funext i
  simp

private def rotateComponentL2Equiv (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    SpinorL2 n ≃ₗᵢ[ℂ] SpinorL2 n :=
  LinearIsometryEquiv.ofSurjective (rotateComponentL2 n U) fun u =>
    ⟨rotateComponentL2 n U.symm u, by
      simpa only [LinearIsometryEquiv.symm_symm] using rotateComponentL2_symm_rotate n U.symm u⟩

private def rotateAmbientL2 (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Spins n => rotateComponentL2Equiv n U

private theorem rotateAmbientL2_core (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    rotateAmbientL2 n U (fermionCoreToL2 n ψ).val = (fermionCoreToL2 n (rotateFermionCore n U ψ)).val := by
  apply PiLp.ext
  intro s
  change rotateComponentL2 n U ((fermionCoreToL2 n ψ).val s) = _
  apply Lp.ext
  exact ((rotateComponentL2_ae n U ((fermionCoreToL2 n ψ).val s)).trans
    ((measurePreserving_rotatePositions n U.symm).quasiMeasurePreserving.ae
      (fermionCoreToL2_coe ψ s))).trans
    (fermionCoreToL2_coe (rotateFermionCore n U ψ) s).symm

private theorem rotateAmbientL2_mem_fermion (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : FermionHilbertL2 n) :
    rotateAmbientL2 n U u.val ∈ fermionL2Submodule n := by
  refine (fermionCoreToL2_denseRange n).induction_on
    (p := fun v => rotateAmbientL2 n U v.val ∈ fermionL2Submodule n) u ?_ ?_
  · exact (isClosed_fermionL2Submodule n).preimage ((rotateAmbientL2 n U).continuous.comp continuous_subtype_val)
  · intro ψ
    rw [rotateAmbientL2_core]
    exact (fermionCoreToL2 n (rotateFermionCore n U ψ)).property

private def rotateFermionL2Isometry (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FermionHilbertL2 n →ₗᵢ[ℂ] FermionHilbertL2 n where
  toFun u := ⟨rotateAmbientL2 n U u.val, rotateAmbientL2_mem_fermion n U u⟩
  map_add' u v := Subtype.ext (map_add (rotateAmbientL2 n U) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (rotateAmbientL2 n U) c u.val)
  norm_map' u := (rotateAmbientL2 n U).norm_map u.val

private theorem rotateFermionL2Isometry_symm_rotate (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : FermionHilbertL2 n) :
    rotateFermionL2Isometry n U.symm (rotateFermionL2Isometry n U u) = u := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  exact rotateComponentL2_symm_rotate n U (u.val s)

/-- Unitary orthogonal pullback on physical spin-summed fermionic (L^2). -/
def rotateFermionL2 (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    FermionHilbertL2 n ≃ₗᵢ[ℂ] FermionHilbertL2 n :=
  LinearIsometryEquiv.ofSurjective (rotateFermionL2Isometry n U) fun u =>
    ⟨rotateFermionL2Isometry n U.symm u, by
      simpa only [LinearIsometryEquiv.symm_symm] using rotateFermionL2Isometry_symm_rotate n U.symm u⟩

theorem rotateFermionL2_core (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : FermionFormCore n) :
    rotateFermionL2 n U (fermionCoreToL2 n ψ) = fermionCoreToL2 n (rotateFermionCore n U ψ) :=
  Subtype.ext (rotateAmbientL2_core U ψ)

theorem rotateFermionL2_symm_rotate (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : FermionHilbertL2 n) :
    rotateFermionL2 n U.symm (rotateFermionL2 n U u) = u :=
  rotateFermionL2Isometry_symm_rotate n U u

theorem rotateFermionL2_ae (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : FermionHilbertL2 n) (s : Spins n) :
    ((rotateFermionL2 n U u).val s : Positions n → ℂ) =ᵐ[volume]
      fun x => u.val s (rotatePositions n U.symm x) :=
  rotateComponentL2_ae n U (u.val s)

theorem formEmbedding_rotateClosedForm (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : sobolevGraphClosure n) :
    formEmbedding n (rotateClosedForm n U u) = rotateFermionL2 n U (formEmbedding n u) := by
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq ((formEmbedding n).continuous.comp (rotateClosedForm n U).continuous)
      ((rotateFermionL2 n U).continuous.comp (formEmbedding n).continuous)) ?_
  intro ψ
  rw [rotateClosedForm_core, formEmbedding_core, formEmbedding_core, rotateFermionL2_core]

theorem closedMass_rotateClosedForm (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (u : sobolevGraphClosure n) :
    closedMass (rotateClosedForm n U u) = closedMass u := by
  rw [closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding,
    formEmbedding_rotateClosedForm, (rotateFermionL2 n U).norm_map]

/-- Simultaneous orthogonal transformation of electrons and nuclei preserves the closed form. -/
theorem closedFragmentEnergyForm_rotate (m : Molecule) (Y : Configuration m) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m (rotateConfiguration m U Y) n (rotateClosedForm n U u) =
      closedFragmentEnergyForm m Y n u := by
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq ((continuous_closedFragmentEnergyForm m (rotateConfiguration m U Y) n).comp
      (rotateClosedForm n U).continuous) (continuous_closedFragmentEnergyForm m Y n)) ?_
  intro ψ
  rw [rotateClosedForm_core, closedFragmentEnergyForm_core, closedFragmentEnergyForm_core]
  exact unnormalizedFragmentEnergyForm_rotate m Y U ψ.property.2

end Isomerization
