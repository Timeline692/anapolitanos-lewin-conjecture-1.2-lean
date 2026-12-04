import Isomerization.FragmentTranslationCoreTransport

open Function Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The inverse fragment change of coordinates on the full electron configuration. -/
def fragmentTranslationPositionsInverse (H : Spatial ≃ₜ Spatial) (z : Positions n) : Positions n :=
  fun i => H.symm (z i)

theorem fragmentTranslationPositionsInverse_leftInverse (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y) :
    LeftInverse (fragmentTranslationPositionsInverse (n := n) H) (fragmentTranslationPositions r c y) := by
  intro x
  funext i
  change H.symm (fragmentTranslationMap r c y (x i)) = x i
  rw [← hH, H.symm_apply_apply]

theorem fragmentTranslationPositionsInverse_rightInverse (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y) :
    RightInverse (fragmentTranslationPositionsInverse (n := n) H) (fragmentTranslationPositions r c y) := by
  intro z
  funext i
  change fragmentTranslationMap r c y (H.symm (z i)) = z i
  rw [← hH, H.apply_symm_apply]

/-- Transport a reference spinor to the laboratory coordinates, with the inverse
square-root Jacobian evaluated at the inverse electronic positions. -/
def fragmentTranslationSpinorPushforward (r : ℝ) (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (ψ : Spinor n) : Spinor n := fun s z =>
  (Real.sqrt (fragmentTranslationJacobian r c y (fragmentTranslationPositionsInverse H z)))⁻¹ •
    ψ s (fragmentTranslationPositionsInverse H z)

/-- The explicit laboratory representative is a right inverse to the weighted pullback. -/
theorem fragmentTranslationSpinorPullback_pushforward (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ : Spinor n) :
    fragmentTranslationSpinorPullback r c y (fragmentTranslationSpinorPushforward r c y H ψ) = ψ := by
  funext s x
  have h := fragmentTranslationPositionsInverse_leftInverse r c y H hH x
  simp only [fragmentTranslationSpinorPullback, fragmentTranslationSpinorPushforward, h, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (fragmentTranslationJacobian_pos r c y hJ x)).ne', one_smul]

theorem contDiff_fragmentTranslationSpinorPushforward (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ : Spinor n) (s : Spins n)
    (hψ : ContDiff ℝ ∞ (ψ s)) :
    ContDiff ℝ ∞ (fragmentTranslationSpinorPushforward r c y H ψ s) := by
  have hInv : ContDiff ℝ ∞ (fragmentTranslationPositionsInverse (n := n) H) :=
    contDiff_pi.mpr fun i => hSmooth.comp (contDiff_apply ℝ Spatial i)
  have hSqrt : ContDiff ℝ ∞ (fun z : Positions n =>
      Real.sqrt (fragmentTranslationJacobian r c y (fragmentTranslationPositionsInverse H z))) :=
    (contDiff_sqrt_fragmentTranslationJacobian r c y hJ).comp hInv
  exact (hSqrt.inv fun z => (Real.sqrt_pos.mpr
    (fragmentTranslationJacobian_pos r c y hJ (fragmentTranslationPositionsInverse H z))).ne').smul (hψ.comp hInv)

theorem hasCompactSupport_fragmentTranslationSpinorPushforward (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (ψ : Spinor n) (s : Spins n) (hψ : HasCompactSupport (ψ s)) :
    HasCompactSupport (fragmentTranslationSpinorPushforward r c y H ψ s) := by
  let G : Positions n ≃ₜ Positions n := Homeomorph.piCongrRight fun _ => H.symm
  have hComp : HasCompactSupport (fun z => ψ s (fragmentTranslationPositionsInverse H z)) :=
    hψ.comp_homeomorph G
  exact hComp.smul_left

theorem antisymmetric_fragmentTranslationSpinorPushforward (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) {ψ : Spinor n} (hψ : antisymmetric ψ) :
    antisymmetric (fragmentTranslationSpinorPushforward r c y H ψ) := by
  intro p s z
  have hPerm : fragmentTranslationPositionsInverse H (z ∘ p) = fragmentTranslationPositionsInverse H z ∘ p := rfl
  have hJ : fragmentTranslationJacobian r c y (fragmentTranslationPositionsInverse H z ∘ p) =
      fragmentTranslationJacobian r c y (fragmentTranslationPositionsInverse H z) :=
    Equiv.prod_comp p fun i => (fderiv ℝ (fragmentTranslationMap r c y) (fragmentTranslationPositionsInverse H z i)).det
  simp only [fragmentTranslationSpinorPushforward, hPerm, hJ, hψ p s, Complex.real_smul]
  ring

/-- Every smooth compactly supported fermionic reference state has the explicit
laboratory representative on the same form core. -/
def fragmentTranslationFormCorePushforward (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) (ψ : FermionFormCore n) : FermionFormCore n :=
  ⟨fragmentTranslationSpinorPushforward r c y H ψ.val,
    antisymmetric_fragmentTranslationSpinorPushforward r c y H ψ.property.1,
    fun s => ⟨contDiff_fragmentTranslationSpinorPushforward r c y H hSmooth hJ ψ.val s (ψ.property.2 s).1,
      hasCompactSupport_fragmentTranslationSpinorPushforward r c y H ψ.val s (ψ.property.2 s).2⟩⟩

theorem fragmentTranslationFormCore_surjective (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    Surjective (fragmentTranslationFormCore (n := n) r c y H hH hJ) := by
  intro ψ
  refine ⟨fragmentTranslationFormCorePushforward r c y H hSmooth hJ ψ, Subtype.ext ?_⟩
  exact fragmentTranslationSpinorPullback_pushforward r c y H hH hJ ψ.val

/-- The weighted pullback is onto the complete antisymmetric Hilbert space. -/
theorem fragmentTranslationFermionIsometry_surjective (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    Surjective (fragmentTranslationFermionIsometry (n := n) r c y hF hJ) := by
  let F := fragmentTranslationFermionIsometry (n := n) r c y hF hJ
  have hClosed : IsClosed (range F) := F.isometry.isUniformInducing.isComplete_range.isClosed
  have hCore : range (fermionCoreToL2 n) ⊆ range F := by
    rintro _ ⟨ψ, rfl⟩
    obtain ⟨φ, hφ⟩ := fragmentTranslationFormCore_surjective r c y H hH hSmooth hJ ψ
    refine ⟨fermionCoreToL2 n φ, ?_⟩
    change fragmentTranslationFermionIsometry r c y hF hJ (fermionCoreToL2 n φ) = _
    rw [← fragmentTranslationFormCore_L2 r c y H hH hF hJ, hφ]
  exact fun x => closure_minimal hCore hClosed (fermionCoreToL2_denseRange n x)

/-- The exact change of electronic coordinates is unitary on the fermionic L² space. -/
def fragmentTranslationFermionEquiv (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) :
    FermionHilbertL2 n ≃ₗᵢ[ℂ] FermionHilbertL2 n :=
  LinearIsometryEquiv.ofSurjective (fragmentTranslationFermionIsometry r c y hF hJ)
    (fragmentTranslationFermionIsometry_surjective r c y H hH hSmooth hF hJ)

end Isomerization
