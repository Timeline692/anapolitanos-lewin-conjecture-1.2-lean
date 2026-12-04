import Isomerization.NuclearReindex
import Isomerization.AssignmentReferenceBasis
import Isomerization.FragmentBallCutoffBasis

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- Reindexing the same charged nuclei preserves the closed physical form. -/
theorem closedFragmentEnergyForm_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a)
    (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m' Y' n u = closedFragmentEnergyForm m Y n u := by
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => closedFragmentEnergyForm m' Y' n v = closedFragmentEnergyForm m Y n v)
    u (isClosed_eq (continuous_closedFragmentEnergyForm m' Y' n)
      (continuous_closedFragmentEnergyForm m Y n)) ?_
  intro ψ
  rw [closedFragmentEnergyForm_core, closedFragmentEnergyForm_core]
  simp only [unnormalizedFragmentEnergyForm,
    nuclearRepulsion_reindex_nuclei m m' Y Y' e hq hY,
    fragmentElectronNuclearAttraction_reindex_nuclei m m' Y Y' e hq hY]

/-- The physical ground eigenspace depends on charged nuclear positions, including
when the nuclei are enumerated as part of different parent fragments. -/
theorem coulombHamiltonianGroundEigenspace_eq_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a) :
    coulombHamiltonianGroundEigenspace m' Y' n =
      coulombHamiltonianGroundEigenspace m Y n := by
  have he : closedFragmentGroundSpace m' Y' n = closedFragmentGroundSpace m Y n := by
    ext u
    simp only [mem_closedFragmentGroundSpace_iff_form_eq,
      closedFragmentEnergyForm_reindex_nuclei m m' Y Y' e hq hY,
      fragmentGroundEnergy_reindex_nuclei m m' Y Y' e hq hY]
  ext f
  simp only [mem_coulombHamiltonianGroundEigenspace_iff_exists_formGround, he]

private theorem span_coulombGroundBasisVectorOfBinding (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) :
    Submodule.span ℂ (Set.range (coulombGroundBasisVectorOfBinding m Y hb)) =
      coulombHamiltonianGroundEigenspace m Y n := by
  let G := coulombHamiltonianGroundEigenspace m Y n
  let b := (coulombGroundOrthonormalBasisOfBinding m Y hb).toBasis
  change Submodule.span ℂ (Set.range (G.subtype ∘ b)) = G
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- The canonical physical basis spans the embedded ground eigenspace. -/
theorem span_ambientCoulombGroundBasisVectorOfBinding (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) :
    Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding m Y hb i).val)) =
      (coulombHamiltonianGroundEigenspace m Y n).map (fermionL2Submodule n).subtype := by
  change Submodule.span ℂ (Set.range ((fermionL2Submodule n).subtype ∘
    coulombGroundBasisVectorOfBinding m Y hb)) = _
  rw [Set.range_comp, ← Submodule.map_span, span_coulombGroundBasisVectorOfBinding]

open private orthonormal_basis_translated_ambient from Isomerization.AssignmentReferenceBasis in
/-- Translating the physical realization of the closed-form basis preserves orthonormality. -/
theorem orthonormal_translated_ambientCoulombGroundBasisFormOfBinding (m : Molecule)
    (Y : Configuration m) (hb : FragmentBindingCondition m Y n) (d : Spatial) :
    Orthonormal ℂ (fun i => (translateFermionL2 n d (formEmbedding n
      (coulombGroundBasisFormOfBinding m Y hb i))).val) := by
  simpa only [formEmbedding_coulombGroundBasisFormOfBinding] using
    orthonormal_basis_translated_ambient m Y hb d

/-- Canonical ground bases before and after a change of nuclear indices and a common
translation span the same physical subspace, independent of the basis choices. -/
theorem span_ambientCoulombGroundBasis_eq_translated_reindex (m m' : Molecule)
    (Z : Configuration m) (Y' : Configuration m') (d : Spatial)
    (e : Fin m.nuclei ≃ Fin m'.nuclei) (hq : ∀ a, m'.charge (e a) = m.charge a)
    (hY : ∀ a, Y'.val (e a) = Z.val a + d)
    (hb : FragmentBindingCondition m Z n) (hb' : FragmentBindingCondition m' Y' n) :
    Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding m' Y' hb' i).val)) =
      Submodule.span ℂ (Set.range (fun i => (translateFermionL2 n d (formEmbedding n
        (coulombGroundBasisFormOfBinding m Z hb i))).val)) := by
  have hre : coulombHamiltonianGroundEigenspace m' Y' n =
      coulombHamiltonianGroundEigenspace m (translate m d Z) n :=
    coulombHamiltonianGroundEigenspace_eq_reindex_nuclei m m' (translate m d Z) Y' e hq hY
  have htr : (coulombHamiltonianGroundEigenspace m Z n).map
      (translateFermionL2 n d).toLinearMap =
      coulombHamiltonianGroundEigenspace m (translate m d Z) n :=
    coulombHamiltonianGroundEigenspace_map_eq_transport m Z (translate m d Z)
      (translateClosedFormEquiv n d) (translateFermionL2Equiv n d)
      (formEmbedding_translateClosedForm n d) (closedFragmentEnergyForm_translate m Z d)
      (fragmentGroundEnergy_translate m Z d n)
  rw [span_ambientCoulombGroundBasisVectorOfBinding, hre, ← htr, ← Submodule.map_comp]
  simp only [formEmbedding_coulombGroundBasisFormOfBinding]
  change _ = Submodule.span ℂ (Set.range (((fermionL2Submodule n).subtype.comp
    (translateFermionL2 n d).toLinearMap) ∘ coulombGroundBasisVectorOfBinding m Z hb))
  rw [Set.range_comp, ← Submodule.map_span, span_coulombGroundBasisVectorOfBinding]

end Isomerization
