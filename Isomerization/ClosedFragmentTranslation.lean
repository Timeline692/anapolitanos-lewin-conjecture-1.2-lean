import Isomerization.ClosedExteriorGap
import Isomerization.FragmentTranslation

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Isomerization

private theorem measurePreserving_electronTranslate (n : ℕ) (d : Spatial) :
    MeasurePreserving (fun x : Positions n => x + fun _ => -d) volume volume :=
  measurePreserving_add_right volume (fun _ => -d : Positions n)

/-- Pull back one spin or derivative component by the common electron translation. -/
def translateComponentL2 (n : ℕ) (d : Spatial) : SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_electronTranslate n d)

theorem translateComponentL2_ae (n : ℕ) (d : Spatial) (u : SpinorL2 n) :
    (translateComponentL2 n d u : Positions n → ℂ) =ᵐ[volume] fun x => u (x + fun _ => -d) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_electronTranslate n d)

theorem translateComponentL2_neg_translate (n : ℕ) (d : Spatial) (u : SpinorL2 n) :
    translateComponentL2 n (-d) (translateComponentL2 n d u) = u := by
  apply Lp.ext
  filter_upwards [translateComponentL2_ae n (-d) (translateComponentL2 n d u),
    (measurePreserving_electronTranslate n (-d)).quasiMeasurePreserving.ae (translateComponentL2_ae n d u)]
      with x hx hy
  rw [hx]
  change translateComponentL2 n d u (x + fun _ => - -d) = _
  rw [show translateComponentL2 n d u (x + fun _ => - -d) =
    u ((x + fun _ => - -d) + fun _ => -d) from hy]
  congr 1
  funext i
  simp only [Pi.add_apply, neg_neg, add_neg_cancel_right]

def translateComponentL2Equiv (n : ℕ) (d : Spatial) : SpinorL2 n ≃ₗᵢ[ℂ] SpinorL2 n :=
  LinearIsometryEquiv.ofSurjective (translateComponentL2 n d) fun u =>
    ⟨translateComponentL2 n (-d) u, by simpa only [neg_neg] using translateComponentL2_neg_translate n (-d) u⟩

private theorem translateComponentL2Equiv_apply (n : ℕ) (d : Spatial) (u : SpinorL2 n) :
    translateComponentL2Equiv n d u = translateComponentL2 n d u := rfl

private def translateJet (n : ℕ) (d : Spatial) : SobolevJet n ≃ₗᵢ[ℂ] SobolevJet n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : JetIndex n => translateComponentL2Equiv n d

private def translateAmbientL2 (n : ℕ) (d : Spatial) : FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Spins n => translateComponentL2Equiv n d

/-- Translation preserves the smooth compactly supported fermionic core. -/
def translateFermionCore (n : ℕ) (d : Spatial) : FermionFormCore n →ₗ[ℂ] FermionFormCore n where
  toFun ψ := ⟨translateSpinor d ψ.val, by
    constructor
    · intro p s x
      unfold translateSpinor
      exact ψ.property.1 p s (x + fun _ => -d)
    · intro s
      exact ⟨(ψ.property.2 s).1.comp (contDiff_id.add contDiff_const),
        (ψ.property.2 s).2.comp_homeomorph (Homeomorph.addRight (fun _ => -d : Positions n))⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem translateFermionCore_val {n : ℕ} (d : Spatial) (ψ : FermionFormCore n) :
    (translateFermionCore n d ψ).val = translateSpinor d ψ.val := rfl

private theorem translateJet_core {n : ℕ} (d : Spatial) (ψ : FermionFormCore n) :
    translateJet n d (formCoreGraph n ψ) = formCoreGraph n (translateFermionCore n d ψ) := by
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · change translateComponentL2 n d (formCoreGraph n ψ (s, none)) = _
    apply Lp.ext
    exact ((translateComponentL2_ae n d (formCoreGraph n ψ (s, none))).trans
      ((measurePreserving_electronTranslate n d).quasiMeasurePreserving.ae (formCoreGraph_massEntry ψ s))).trans
        (formCoreGraph_massEntry (translateFermionCore n d ψ) s).symm
  · change translateComponentL2 n d (formCoreGraph n ψ (s, some (i, j))) = _
    apply Lp.ext
    filter_upwards [translateComponentL2_ae n d (formCoreGraph n ψ (s, some (i, j))),
      (measurePreserving_electronTranslate n d).quasiMeasurePreserving.ae (formCoreGraph_derivativeEntry ψ s i j),
      formCoreGraph_derivativeEntry (translateFermionCore n d ψ) s i j] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    change fderiv ℝ (ψ.val s) (x + fun _ => -d) (coordinateDirection i j) =
      fderiv ℝ (fun y => ψ.val s (y + fun _ => -d)) x (coordinateDirection i j)
    rw [fderiv_comp_add_right]

private theorem translateAmbientL2_core {n : ℕ} (d : Spatial) (ψ : FermionFormCore n) :
    translateAmbientL2 n d (fermionCoreToL2 n ψ).val = (fermionCoreToL2 n (translateFermionCore n d ψ)).val := by
  apply PiLp.ext
  intro s
  change translateComponentL2 n d ((fermionCoreToL2 n ψ).val s) = _
  apply Lp.ext
  exact ((translateComponentL2_ae n d ((fermionCoreToL2 n ψ).val s)).trans
    ((measurePreserving_electronTranslate n d).quasiMeasurePreserving.ae (fermionCoreToL2_coe ψ s))).trans
      (fermionCoreToL2_coe (translateFermionCore n d ψ) s).symm

private theorem translateJet_mem_graph (n : ℕ) (d : Spatial) (u : sobolevGraphClosure n) :
    translateJet n d u.val ∈ sobolevGraphClosure n := by
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => translateJet n d v.val ∈ sobolevGraphClosure n) u ?_ ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      ((translateJet n d).continuous.comp continuous_subtype_val)
  · intro ψ
    rw [formCoreToClosure_val, translateJet_core]
    exact (formCoreToClosure n (translateFermionCore n d ψ)).property

private theorem translateAmbientL2_mem_fermion (n : ℕ) (d : Spatial) (u : FermionHilbertL2 n) :
    translateAmbientL2 n d u.val ∈ fermionL2Submodule n := by
  refine (fermionCoreToL2_denseRange n).induction_on
    (p := fun v => translateAmbientL2 n d v.val ∈ fermionL2Submodule n) u ?_ ?_
  · exact (isClosed_fermionL2Submodule n).preimage
      ((translateAmbientL2 n d).continuous.comp continuous_subtype_val)
  · intro ψ
    rw [translateAmbientL2_core]
    exact (fermionCoreToL2 n (translateFermionCore n d ψ)).property

/-- Common translation of state values and derivatives on the closed graph. -/
def translateClosedForm (n : ℕ) (d : Spatial) : sobolevGraphClosure n →ₗᵢ[ℂ] sobolevGraphClosure n where
  toFun u := ⟨translateJet n d u.val, translateJet_mem_graph n d u⟩
  map_add' u v := Subtype.ext (map_add (translateJet n d) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (translateJet n d) c u.val)
  norm_map' u := (translateJet n d).norm_map u.val

/-- Physical fermionic translation on the spin-summed L² space. -/
def translateFermionL2 (n : ℕ) (d : Spatial) : FermionHilbertL2 n →ₗᵢ[ℂ] FermionHilbertL2 n where
  toFun u := ⟨translateAmbientL2 n d u.val, translateAmbientL2_mem_fermion n d u⟩
  map_add' u v := Subtype.ext (map_add (translateAmbientL2 n d) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (translateAmbientL2 n d) c u.val)
  norm_map' u := (translateAmbientL2 n d).norm_map u.val

theorem translateClosedForm_core {n : ℕ} (d : Spatial) (ψ : FermionFormCore n) :
    translateClosedForm n d (formCoreToClosure n ψ) = formCoreToClosure n (translateFermionCore n d ψ) :=
  Subtype.ext (translateJet_core d ψ)

theorem translateFermionL2_core {n : ℕ} (d : Spatial) (ψ : FermionFormCore n) :
    translateFermionL2 n d (fermionCoreToL2 n ψ) = fermionCoreToL2 n (translateFermionCore n d ψ) :=
  Subtype.ext (translateAmbientL2_core d ψ)

theorem translateClosedForm_neg_translate (n : ℕ) (d : Spatial) (u : sobolevGraphClosure n) :
    translateClosedForm n (-d) (translateClosedForm n d u) = u := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  exact translateComponentL2_neg_translate n d (u.val i)

theorem translateFermionL2_neg_translate (n : ℕ) (d : Spatial) (u : FermionHilbertL2 n) :
    translateFermionL2 n (-d) (translateFermionL2 n d u) = u := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  exact translateComponentL2_neg_translate n d (u.val s)

theorem formEmbedding_translateClosedForm (n : ℕ) (d : Spatial) (u : sobolevGraphClosure n) :
    formEmbedding n (translateClosedForm n d u) = translateFermionL2 n d (formEmbedding n u) := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  rfl

theorem closedMass_translateClosedForm (n : ℕ) (d : Spatial) (u : sobolevGraphClosure n) :
    closedMass (translateClosedForm n d u) = closedMass u := by
  rw [closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding,
    formEmbedding_translateClosedForm, (translateFermionL2 n d).norm_map]

private theorem totalFragmentPotential_translate (m : Molecule) (Y : Configuration m) (d : Spatial)
    {n : ℕ} (x : Positions n) :
    nuclearRepulsion m (translate m d Y) +
      fragmentElectronicPotential m (translate m d Y) (x + fun _ => d) =
    nuclearRepulsion m Y + fragmentElectronicPotential m Y x := by
  change nuclearRepulsion m (translate m d Y) +
    (repulsionSum (fun _ => 1) (x + fun _ => d) -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i + d) (Y.val a + d)) =
    nuclearRepulsion m Y + (repulsionSum (fun _ => 1) x -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a))
  simp only [nuclearRepulsion, repulsionSum, translate, Pi.add_apply, invDistance_translate]

/-- Homogeneous covariance on the full smooth core, including the nuclear term. -/
theorem unnormalizedFragmentEnergyForm_translate_core (m : Molecule) (Y : Configuration m) (d : Spatial)
    {n : ℕ} (ψ : FermionFormCore n) :
    unnormalizedFragmentEnergyForm m (translate m d Y) n (translateFermionCore n d ψ).val =
      unnormalizedFragmentEnergyForm m Y n ψ.val := by
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m (translate m d Y) _
    (translateFermionCore n d ψ).property.2,
    unnormalizedFragmentEnergyForm_eq_integral_density m Y _ ψ.property.2]
  have hpot (x : Positions n) : nuclearRepulsion m (translate m d Y) +
      fragmentElectronicPotential m (translate m d Y) x =
      nuclearRepulsion m Y + fragmentElectronicPotential m Y (x + fun _ => -d) := by
    simpa only [translate_neg_translate] using
      (totalFragmentPotential_translate m (translate m d Y) (-d) x).symm
  apply Finset.sum_congr rfl
  intro s _
  change (∫ x, fragmentFormDensity m (translate m d Y) (translateSpinor d ψ.val) s x) = _
  unfold fragmentFormDensity translateSpinor
  simp only [fderiv_comp_add_right, hpot]
  exact integral_add_right_eq_self (μ := (volume : Measure (Positions n)))
    (fragmentFormDensity m Y ψ.val s) (fun _ => -d)

/-- Simultaneous translation of nuclei and electrons leaves the closed form unchanged. -/
theorem closedFragmentEnergyForm_translate (m : Molecule) (Y : Configuration m) (d : Spatial)
    {n : ℕ} (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m (translate m d Y) n (translateClosedForm n d u) =
      closedFragmentEnergyForm m Y n u := by
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => closedFragmentEnergyForm m (translate m d Y) n (translateClosedForm n d v) =
      closedFragmentEnergyForm m Y n v) u ?_ ?_
  · exact isClosed_eq ((continuous_closedFragmentEnergyForm m (translate m d Y) n).comp
      (translateClosedForm n d).continuous) (continuous_closedFragmentEnergyForm m Y n)
  · intro ψ
    rw [translateClosedForm_core, closedFragmentEnergyForm_core, closedFragmentEnergyForm_core]
    exact unnormalizedFragmentEnergyForm_translate_core m Y d ψ

end Isomerization
