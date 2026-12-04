import Isomerization.Coulomb
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Set
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-- Compose the half-turn about `a` with the half-turn about the bisector.
For unit `a` and `b` with `b ≠ -a` this is a proper rotation taking `a` to `b`. -/
def spatialAxisRotation (a b : Spatial) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  (ℝ ∙ a).reflection.trans (ℝ ∙ (a + b)).reflection

private theorem spatialOrthogonalSpan_finrank {x : Spatial} (hx : x ≠ 0) :
    Module.finrank ℝ (ℝ ∙ x)ᗮ = 2 := by
  have h := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx, show Module.finrank ℝ Spatial = 3 from finrank_euclideanSpace_fin] at h
  omega

private theorem spatialLineReflection_det {x : Spatial} (hx : x ≠ 0) :
    (ℝ ∙ x).reflection.det = 1 := by
  rw [Submodule.linearEquiv_det_reflection, spatialOrthogonalSpan_finrank hx]
  norm_num

theorem spatialAxisRotation_det {a b : Spatial} (ha : a ≠ 0) (hab : a + b ≠ 0) :
    (spatialAxisRotation a b).det = 1 := by
  change LinearEquiv.det ((ℝ ∙ a).reflection.toLinearEquiv.trans (ℝ ∙ (a + b)).reflection.toLinearEquiv) = 1
  rw [LinearEquiv.det_trans, spatialLineReflection_det ha, spatialLineReflection_det hab, one_mul]

theorem spatialAxisRotation_apply_axis {a b : Spatial} (h : ‖a‖ = ‖b‖) :
    spatialAxisRotation a b a = b := by
  have hImage := Submodule.reflection_sub (v := a) (w := -b) (by rw [norm_neg]; exact h)
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply] at hImage
  change (ℝ ∙ (a + b)).reflection ((ℝ ∙ a).reflection a) = b
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a)]
  exact neg_injective hImage

theorem spatialAxisRotation_self (a : Spatial) :
    spatialAxisRotation a a = LinearIsometryEquiv.refl ℝ Spatial := by
  have hSpan : (ℝ ∙ (a + a)) = ℝ ∙ a := by
    rw [← two_smul ℝ a]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr two_ne_zero) a
  have hReflection : (ℝ ∙ (a + a)).reflection = (ℝ ∙ a).reflection :=
    congrArg (fun K : Submodule ℝ Spatial => K.reflection) hSpan
  exact (congrArg (fun R => (ℝ ∙ a).reflection.trans R) hReflection).trans
    (Submodule.reflection_trans_reflection (ℝ ∙ a))

/-- Proper spatial rotations act transitively on unit directions. The antipodal
case uses a half-turn about a line in the orthogonal plane. -/
theorem exists_properSpatialRotation_apply_axis {a b : Spatial} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Spatial ≃ₗᵢ[ℝ] Spatial, U.det = 1 ∧ U a = b := by
  have ha₀ : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  by_cases hSum : a + b = 0
  · letI : Nontrivial (ℝ ∙ a)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ)
      (by rw [spatialOrthogonalSpan_finrank ha₀]; decide)
    obtain ⟨v, hv⟩ := exists_ne (0 : (ℝ ∙ a)ᗮ)
    have hv₀ : v.val ≠ 0 := fun h => hv (Subtype.ext h)
    have hPerp : a ∈ (ℝ ∙ v.val)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property)
    refine ⟨(ℝ ∙ v.val).reflection, spatialLineReflection_det hv₀, ?_⟩
    calc
      (ℝ ∙ v.val).reflection a = -a := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hPerp
      _ = a + b - a := by rw [hSum, zero_sub]
      _ = b := by abel
  · exact ⟨spatialAxisRotation a b, spatialAxisRotation_det ha₀ hSum,
      spatialAxisRotation_apply_axis (ha.trans hb.symm)⟩

/-- The bisector construction is continuous on its nonantipodal domain,
in each spatial coordinate of its action. -/
theorem continuousOn_spatialAxisRotation_apply (a w : Spatial) :
    ContinuousOn (fun b => spatialAxisRotation a b w) {b | a + b ≠ 0} := by
  let D : Set Spatial := {b | a + b ≠ 0}
  let w₀ := (ℝ ∙ a).reflection w
  let P (b : Spatial) := (⟪a + b, w₀⟫_ℝ / ‖a + b‖ ^ 2) • (a + b)
  have hA : ContinuousOn (fun b : Spatial => a + b) D :=
    (continuous_const.add continuous_id).continuousOn
  have hDenom : ∀ b ∈ D, ‖a + b‖ ^ 2 ≠ 0 := fun _ hb => pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  have hP : ContinuousOn P D := ((hA.inner continuousOn_const).div (hA.norm.pow 2) hDenom).smul hA
  apply ((hP.add hP).sub continuousOn_const).congr
  intro b _
  change (ℝ ∙ (a + b)).reflection w₀ = P b + P b - w₀
  rw [Submodule.reflection_singleton_apply, two_smul]
  rfl

set_option maxHeartbeats 1000000 in
/-- A local section of the oriented axis map through any given proper rotation.
Continuity is stated in the evaluations that give the rotation its matrix
coordinates. -/
theorem exists_properSpatialRotation_axisSection (U : Spatial ≃ₗᵢ[ℝ] Spatial) (hU : U.det = 1)
    (a : Spatial) (ha : ‖a‖ = 1) :
    ∃ V : Spatial → (Spatial ≃ₗᵢ[ℝ] Spatial),
      V (U a) = U ∧
      (∀ b, ‖b‖ = 1 → U a + b ≠ 0 → (V b).det = 1 ∧ V b a = b) ∧
      ∀ w, ContinuousOn (fun b => V b w) {b | U a + b ≠ 0} := by
  let V (b : Spatial) := U.trans (spatialAxisRotation (U a) b)
  have hNorm : ‖U a‖ = 1 := (U.norm_map a).trans ha
  have hNonzero : U a ≠ 0 := norm_ne_zero_iff.mp (hNorm.symm ▸ one_ne_zero)
  refine ⟨V, ?_, ?_, fun w => continuousOn_spatialAxisRotation_apply (U a) (U w)⟩
  · simp only [V, spatialAxisRotation_self, LinearIsometryEquiv.trans_refl]
  · intro b hb hSum
    constructor
    · change (U.toLinearEquiv.trans (spatialAxisRotation (U a) b).toLinearEquiv).det = 1
      rw [LinearEquiv.det_trans, spatialAxisRotation_det hNonzero hSum, hU, one_mul]
    · change spatialAxisRotation (U a) b (U a) = b
      exact spatialAxisRotation_apply_axis (hNorm.trans hb.symm)

end Isomerization
