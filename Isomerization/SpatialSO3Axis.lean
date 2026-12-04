import Isomerization.PuncturedSpatialSphere
import Isomerization.SpatialAxisRotations
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Instances.Matrix

open Set
open scoped Matrix InnerProductSpace

noncomputable section
namespace Isomerization

/-- The labelled spatial rotation group, with the subspace topology of real
three by three matrices. -/
abbrev SpatialSO3 := ↥(Matrix.specialOrthogonalGroup (Fin 3) ℝ)

namespace SpatialSO3

private def matrixAction : Matrix (Fin 3) (Fin 3) ℝ ≃⋆* (Spatial →L[ℝ] Spatial) :=
  { (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toMulEquiv with
    map_star' := map_star (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) }

private def orthogonalIsometry : ↥(Matrix.orthogonalGroup (Fin 3) ℝ) ≃* (Spatial ≃ₗᵢ[ℝ] Spatial) :=
  (unitary.mapEquiv matrixAction).toMulEquiv.trans unitary.linearIsometryEquiv

private theorem orthogonalIsometry_toLinearMap (A : ↥(Matrix.orthogonalGroup (Fin 3) ℝ)) :
    (orthogonalIsometry A).toLinearEquiv.toLinearMap = A.val.toEuclideanLin := rfl

private theorem orthogonalIsometry_det (A : ↥(Matrix.orthogonalGroup (Fin 3) ℝ)) :
    ((orthogonalIsometry A).det : ℝ) = A.val.det := by
  simp only [LinearEquiv.coe_det]
  rw [orthogonalIsometry_toLinearMap, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, LinearMap.toMatrix_toLin]

/-- The Euclidean action of the rotation matrix. -/
def toIsometry (A : SpatialSO3) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  orthogonalIsometry ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩

theorem toIsometry_apply (A : SpatialSO3) (x : Spatial) : toIsometry A x = A.val.toEuclideanLin x := rfl

theorem toIsometry_det (A : SpatialSO3) : (toIsometry A).det = 1 := by
  apply Units.ext
  exact (orthogonalIsometry_det ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩).trans
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2

theorem toIsometry_mul (A B : SpatialSO3) : toIsometry (A * B) = toIsometry A * toIsometry B :=
  orthogonalIsometry.map_mul ⟨A.val, (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩
    ⟨B.val, (Matrix.mem_specialOrthogonalGroup_iff.mp B.property).1⟩

theorem toIsometry_injective : Function.Injective toIsometry := fun _ _ h =>
  Subtype.ext (congrArg (fun R : ↥(Matrix.orthogonalGroup (Fin 3) ℝ) => R.val) (orthogonalIsometry.injective h))

theorem toIsometry_one : toIsometry 1 = 1 := orthogonalIsometry.map_one

theorem toIsometry_inv (A : SpatialSO3) : toIsometry A⁻¹ = (toIsometry A)⁻¹ := by
  let f : SpatialSO3 →* (Spatial ≃ₗᵢ[ℝ] Spatial) :=
    { toFun := toIsometry
      map_one' := toIsometry_one
      map_mul' := toIsometry_mul }
  exact map_inv f A

/-- The matrix in the standard orthonormal basis of a proper Euclidean
isometry. -/
def ofIsometry (U : Spatial ≃ₗᵢ[ℝ] Spatial) (hU : U.det = 1) : SpatialSO3 := by
  let A := orthogonalIsometry.symm U
  refine ⟨A.val, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨A.property, ?_⟩⟩
  calc
    A.val.det = ((orthogonalIsometry A).det : ℝ) := (orthogonalIsometry_det A).symm
    _ = (U.det : ℝ) := congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => (t.det : ℝ))
      (orthogonalIsometry.apply_symm_apply U)
    _ = 1 := congrArg (fun t : ℝˣ => (t : ℝ)) hU

@[simp] theorem toIsometry_ofIsometry (U : Spatial ≃ₗᵢ[ℝ] Spatial) (hU : U.det = 1) :
    toIsometry (ofIsometry U hU) = U := orthogonalIsometry.apply_symm_apply U

theorem ofIsometry_val_eq_toMatrix (U : Spatial ≃ₗᵢ[ℝ] Spatial) (hU : U.det = 1) :
    (ofIsometry U hU).val = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis U.toLinearEquiv.toLinearMap := by
  apply Matrix.toEuclideanLin.injective
  have h := congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => t.toLinearEquiv.toLinearMap)
    (toIsometry_ofIsometry U hU)
  change (ofIsometry U hU).val.toEuclideanLin = U.toLinearEquiv.toLinearMap at h
  exact h.trans (LinearEquiv.apply_symm_apply _ _).symm

/-- Evaluate a rotation on a fixed unit axis. -/
def axis (a : UnitSpatialSphere) (A : SpatialSO3) : UnitSpatialSphere :=
  ⟨toIsometry A a.val, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using a.property⟩

@[simp] theorem axis_mul (a : UnitSpatialSphere) (A B : SpatialSO3) :
    axis a (A * B) = axis (axis a B) A := by
  apply Subtype.ext
  exact congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => t a.val) (toIsometry_mul A B)

@[simp] theorem axis_one (a : UnitSpatialSphere) : axis a 1 = a := by
  apply Subtype.ext
  exact congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => t a.val) toIsometry_one

theorem axis_surjective (a : UnitSpatialSphere) : Function.Surjective (axis a) := by
  intro b
  have ha : ‖a.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using a.property
  have hb : ‖b.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using b.property
  obtain ⟨U, hU, hAxis⟩ := exists_properSpatialRotation_apply_axis ha hb
  exact ⟨ofIsometry U hU, Subtype.ext ((congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => t a.val)
    (toIsometry_ofIsometry U hU)).trans hAxis)⟩

theorem continuous_axis (a : UnitSpatialSphere) : Continuous (axis a) := by
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Spatial :=
    (LinearMap.applyₗ (R := ℝ) a.val).comp Matrix.toEuclideanLin.toLinearMap
  have h : Continuous (fun A : SpatialSO3 => L A.val) :=
    L.continuous_of_finiteDimensional.comp continuous_subtype_val
  exact h.subtype_mk _

private theorem continuous_ofIsometry_family {X : Type*} [TopologicalSpace X]
    (V : X → Spatial ≃ₗᵢ[ℝ] Spatial) (hProper : ∀ x, (V x).det = 1)
    (hEval : ∀ w, Continuous (fun x => V x w)) :
    Continuous (fun x => ofIsometry (V x) (hProper x)) := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hEntry (i j : Fin 3) : Continuous (fun x => (ofIsometry (V x) (hProper x)).val i j) := by
    have hCoord := (b.coord i).continuous_of_finiteDimensional.comp (hEval (b j))
    change Continuous (fun x => b.repr (V x (b j)) i) at hCoord
    simpa only [ofIsometry_val_eq_toMatrix, LinearMap.toMatrix_apply] using hCoord
  have hRaw : Continuous (fun x => (ofIsometry (V x) (hProper x)).val) :=
    continuous_pi fun i => continuous_pi fun j => hEntry i j
  exact hRaw.subtype_mk _

/-- The bisector section through a given frame, now with continuity in the
subspace topology of matrices. -/
theorem exists_axisSection (a : UnitSpatialSphere) (A : SpatialSO3) :
    ∃ D : Set UnitSpatialSphere, IsOpen D ∧ ∃ hAt : axis a A ∈ D,
      ∃ L : D → SpatialSO3, Continuous L ∧ L ⟨axis a A, hAt⟩ = A ∧
        ∀ b, axis a (L b) = b.val := by
  let b₀ := axis a A
  let U := toIsometry A
  have ha : ‖a.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using a.property
  obtain ⟨V, hAt, hProper, hEval⟩ := exists_properSpatialRotation_axisSection U (toIsometry_det A) a.val ha
  let D : Set UnitSpatialSphere := {b | b₀.val + b.val ≠ 0}
  have hb₀Norm : ‖b₀.val‖ = 1 := (U.norm_map a.val).trans ha
  have hZero : b₀.val ≠ 0 := norm_ne_zero_iff.mp
    (show ‖b₀.val‖ ≠ 0 from hb₀Norm.symm ▸ one_ne_zero)
  have hb₀ : b₀ ∈ D := by
    change b₀.val + b₀.val ≠ 0
    rw [← two_smul ℝ b₀.val]
    exact smul_ne_zero (by norm_num) hZero
  have hD : IsOpen D := (isClosed_eq (continuous_const.add continuous_subtype_val) continuous_const).isOpen_compl
  have hDet (b : D) : (V b.val.val).det = 1 :=
    (hProper b.val.val (by simpa only [Metric.mem_sphere, dist_zero_right] using b.val.property) b.property).1
  let L (b : D) := ofIsometry (V b.val.val) (hDet b)
  have hContinuous : Continuous L := continuous_ofIsometry_family _ _ fun w =>
    (hEval w).comp_continuous (continuous_subtype_val.comp continuous_subtype_val) (fun b => b.property)
  have hLift (b : D) : axis a (L b) = b.val := by
    apply Subtype.ext
    exact (congrArg (fun t : Spatial ≃ₗᵢ[ℝ] Spatial => t a.val) (toIsometry_ofIsometry _ _)).trans
      (hProper b.val.val (by simpa only [Metric.mem_sphere, dist_zero_right] using b.val.property) b.property).2
  have hLA : L ⟨b₀, hb₀⟩ = A := toIsometry_injective ((toIsometry_ofIsometry _ _).trans hAt)
  exact ⟨D, hD, hb₀, L, hContinuous, hLA, hLift⟩

/-- The concrete axis projection from the matrix rotation group is open. -/
theorem isOpenMap_axis (a : UnitSpatialSphere) : IsOpenMap (axis a) := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨A, hAO, rfl⟩
  obtain ⟨D, hD, hA, L, hContinuous, hLA, hLift⟩ := exists_axisSection a A
  have hN : IsOpen ((Subtype.val : D → UnitSpatialSphere) '' (L ⁻¹' O)) :=
    hD.isOpenMap_subtype_val _ (hO.preimage hContinuous)
  have hIn : L ⟨axis a A, hA⟩ ∈ O := hLA.symm ▸ hAO
  refine Filter.mem_of_superset (hN.mem_nhds ⟨⟨axis a A, hA⟩, hIn, rfl⟩) ?_
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨L b, hb, hLift b⟩

theorem continuous_multiplication : Continuous (fun p : SpatialSO3 × SpatialSO3 => p.1 * p.2) :=
  ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem continuous_inverse : Continuous (fun A : SpatialSO3 => A⁻¹) := by
  have hVal : Continuous (fun A : SpatialSO3 => A.val) := continuous_subtype_val
  exact hVal.matrix_transpose.subtype_mk _

end SpatialSO3

end Isomerization
