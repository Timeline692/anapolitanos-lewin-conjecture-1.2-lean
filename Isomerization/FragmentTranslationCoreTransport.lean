import Isomerization.FragmentTranslationKineticDerivative

open Filter Function MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem contDiff_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) :
    ContDiff ℝ ∞ (fragmentTranslationPositions (n := n) r c y) :=
  contDiff_pi.mpr fun i => (contDiff_fragmentTranslationMap r c y).comp (contDiff_apply ℝ Spatial i)

/-- The Jacobian pullback is complex linear and isometric on the actual
spin-summed L² space. -/
def fragmentTranslationAmbientIsometry (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) :
    FermionAmbientL2 n →ₗᵢ[ℂ] FermionAmbientL2 n where
  toFun := fragmentTranslationAmbientPullback r c y hF hJ
  norm_map' := norm_fragmentTranslationAmbientPullback r c y hF hJ
  map_add' ψ φ := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    filter_upwards [fragmentTranslationAmbientPullback_ae r c y hF hJ (ψ + φ) s,
      fragmentTranslationAmbientPullback_ae r c y hF hJ ψ s,
      fragmentTranslationAmbientPullback_ae r c y hF hJ φ s,
      Lp.coeFn_add (fragmentTranslationAmbientPullback r c y hF hJ ψ s)
        (fragmentTranslationAmbientPullback r c y hF hJ φ s),
      (quasiMeasurePreserving_fragmentTranslationPositions r c y hF hJ).ae
        (Lp.coeFn_add (ψ s) (φ s))] with x hSum hψ hφ hAdd hAt
    change (fragmentTranslationAmbientPullback r c y hF hJ (ψ + φ) s) x =
      (fragmentTranslationAmbientPullback r c y hF hJ ψ s +
        fragmentTranslationAmbientPullback r c y hF hJ φ s) x
    rw [hSum, hAdd]
    change fragmentTranslationSpinorPullback r c y (fun t => (ψ + φ) t) s x =
      fragmentTranslationAmbientPullback r c y hF hJ ψ s x +
        fragmentTranslationAmbientPullback r c y hF hJ φ s x
    rw [hψ, hφ]
    change Real.sqrt (fragmentTranslationJacobian r c y x) •
      ((ψ s + φ s) (fragmentTranslationPositions r c y x)) = _
    change (ψ s + φ s) (fragmentTranslationPositions r c y x) =
      ψ s (fragmentTranslationPositions r c y x) + φ s (fragmentTranslationPositions r c y x) at hAt
    rw [hAt, smul_add]
    rfl
  map_smul' a ψ := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    filter_upwards [fragmentTranslationAmbientPullback_ae r c y hF hJ (a • ψ) s,
      fragmentTranslationAmbientPullback_ae r c y hF hJ ψ s,
      Lp.coeFn_smul a (fragmentTranslationAmbientPullback r c y hF hJ ψ s),
      (quasiMeasurePreserving_fragmentTranslationPositions r c y hF hJ).ae
        (Lp.coeFn_smul a (ψ s))] with x hScalar hψ hSmul hAt
    change (fragmentTranslationAmbientPullback r c y hF hJ (a • ψ) s) x =
      (a • fragmentTranslationAmbientPullback r c y hF hJ ψ s) x
    rw [hScalar, hSmul]
    change fragmentTranslationSpinorPullback r c y (fun t => (a • ψ) t) s x =
      a • fragmentTranslationAmbientPullback r c y hF hJ ψ s x
    rw [hψ]
    change Real.sqrt (fragmentTranslationJacobian r c y x) •
      ((a • ψ s) (fragmentTranslationPositions r c y x)) = _
    change (a • ψ s) (fragmentTranslationPositions r c y x) =
      a • ψ s (fragmentTranslationPositions r c y x) at hAt
    rw [hAt]
    unfold fragmentTranslationSpinorPullback
    exact smul_comm (Real.sqrt (fragmentTranslationJacobian r c y x)) a
      (ψ s (fragmentTranslationPositions r c y x))

/-- Transport restricted to the antisymmetric physical Hilbert space. -/
def fragmentTranslationFermionIsometry (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) :
    FermionHilbertL2 n →ₗᵢ[ℂ] FermionHilbertL2 n where
  toLinearMap := ((fragmentTranslationAmbientIsometry r c y hF hJ).toLinearMap.comp
    (fermionL2Submodule n).subtype).codRestrict (fermionL2Submodule n) fun ψ =>
      fragmentTranslationAmbientPullback_mem_fermionL2Submodule r c y hF hJ ψ.property
  norm_map' ψ := norm_fragmentTranslationAmbientPullback r c y hF hJ ψ.val

theorem hasCompactSupport_fragmentTranslationSpinorPullback (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (ψ : Spinor n) (s : Spins n) (hψ : HasCompactSupport (ψ s)) :
    HasCompactSupport (fragmentTranslationSpinorPullback r c y ψ s) := by
  let Hn : Positions n ≃ₜ Positions n := Homeomorph.piCongrRight fun _ => H
  have hP : (Hn : Positions n → Positions n) = fragmentTranslationPositions r c y := by
    funext x i
    exact congrFun hH (x i)
  have hComp := hψ.comp_homeomorph Hn
  rw [hP] at hComp
  exact hComp.smul_left

/-- The exact weighted change of variables acts on the compactly supported
smooth antisymmetric form core. -/
def fragmentTranslationFormCore (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) :
    FermionFormCore n →ₗ[ℂ] FermionFormCore n where
  toFun ψ := ⟨fragmentTranslationSpinorPullback r c y ψ.val,
    antisymmetric_fragmentTranslationSpinorPullback r c y ψ.property.1, fun s =>
      ⟨(contDiff_sqrt_fragmentTranslationJacobian r c y hJ).smul
          ((ψ.property.2 s).1.comp (contDiff_fragmentTranslationPositions r c y)),
        hasCompactSupport_fragmentTranslationSpinorPullback r c y H hH ψ.val s (ψ.property.2 s).2⟩⟩
  map_add' ψ φ := by
    apply Subtype.ext
    funext s x
    exact smul_add _ _ _
  map_smul' a ψ := by
    apply Subtype.ext
    funext s x
    exact smul_comm (Real.sqrt (fragmentTranslationJacobian r c y x)) a _

theorem fragmentTranslationFormCore_L2 (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (ψ : FermionFormCore n) :
    fermionCoreToL2 n (fragmentTranslationFormCore r c y H hH hJ ψ) =
      fragmentTranslationFermionIsometry r c y hF hJ (fermionCoreToL2 n ψ) := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [fermionCoreToL2_coe (fragmentTranslationFormCore r c y H hH hJ ψ) s,
    fragmentTranslationAmbientPullback_ae r c y hF hJ (fermionCoreToL2 n ψ).val s,
    (quasiMeasurePreserving_fragmentTranslationPositions r c y hF hJ).ae
      (fermionCoreToL2_coe ψ s)] with x hLeft hRight hx
  change (fermionCoreToL2 n (fragmentTranslationFormCore r c y H hH hJ ψ)).val s x =
    fragmentTranslationAmbientPullback r c y hF hJ (fermionCoreToL2 n ψ).val s x
  rw [hLeft, hRight]
  change Real.sqrt (fragmentTranslationJacobian r c y x) • ψ.val s (fragmentTranslationPositions r c y x) =
    Real.sqrt (fragmentTranslationJacobian r c y x) • (fermionCoreToL2 n ψ).val s (fragmentTranslationPositions r c y x)
  exact congrArg (Real.sqrt (fragmentTranslationJacobian r c y x) • ·) hx.symm

end Isomerization
