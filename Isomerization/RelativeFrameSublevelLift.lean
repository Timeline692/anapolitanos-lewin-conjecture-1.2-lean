import Isomerization.AngularSublevelLift
import Isomerization.SpatialSO3Topology

open Set

noncomputable section
namespace Isomerization.SpatialSO3

/-- The line of centers in the first body frame and the second frame relative
to the first. -/
def relativeFrameAngles (e : UnitSpatialSphere) (p : SpatialSO3 × SpatialSO3) :
    UnitSpatialSphere × SpatialSO3 := (axis e p.1⁻¹, p.1⁻¹ * p.2)

private def relativeRotationHomeomorph : (SpatialSO3 × SpatialSO3) ≃ₜ (SpatialSO3 × SpatialSO3) where
  toFun p := (p.1, p.1⁻¹ * p.2)
  invFun p := (p.1, p.1 * p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change p.1 * (p.1⁻¹ * p.2) = p.2
      group
  right_inv p := by
    apply Prod.ext
    · rfl
    · change p.1⁻¹ * (p.1 * p.2) = p.2
      group
  continuous_toFun := continuous_fst.prodMk
    (continuous_multiplication.comp ((continuous_inverse.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk continuous_multiplication

private def inversionHomeomorph : SpatialSO3 ≃ₜ SpatialSO3 where
  toFun U := U⁻¹
  invFun U := U⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  continuous_toFun := continuous_inverse
  continuous_invFun := continuous_inverse

private def bodyAxis (e : UnitSpatialSphere) (U : SpatialSO3) := axis e U⁻¹

private theorem continuous_bodyAxis (e : UnitSpatialSphere) : Continuous (bodyAxis e) :=
  (continuous_axis e).comp continuous_inverse

private theorem isOpenMap_bodyAxis (e : UnitSpatialSphere) : IsOpenMap (bodyAxis e) :=
  (isOpenMap_axis e).comp inversionHomeomorph.isOpenMap

theorem continuous_relativeFrameAngles (e : UnitSpatialSphere) : Continuous (relativeFrameAngles e) := by
  have h : Continuous (Prod.map (bodyAxis e) (id : SpatialSO3 → SpatialSO3)) :=
    ((continuous_bodyAxis e).comp continuous_fst).prodMk continuous_snd
  exact h.comp relativeRotationHomeomorph.continuous

theorem isOpenMap_relativeFrameAngles (e : UnitSpatialSphere) : IsOpenMap (relativeFrameAngles e) := by
  have h : IsOpenMap (Prod.map (bodyAxis e) (id : SpatialSO3 → SpatialSO3)) :=
    (isOpenMap_bodyAxis e).prodMap IsOpenMap.id
  exact h.comp relativeRotationHomeomorph.isOpenMap

/-- All frames realizing one relative orientation form a path-connected
fibre, parametrized by the allowed first frames and their common rotations. -/
theorem isPathConnected_relativeFrameAngles_fibre (e : UnitSpatialSphere) (p : UnitSpatialSphere × SpatialSO3) :
    IsPathConnected (relativeFrameAngles e ⁻¹' {p}) := by
  let lift (U : SpatialSO3) := (U, U * p.2)
  let A := bodyAxis e ⁻¹' {p.1}
  have hPath : IsPathConnected A :=
    inversionHomeomorph.isPathConnected_preimage.mpr (isPathConnected_axis_fibre e p.1)
  have hMul : Continuous (fun U : SpatialSO3 => U * p.2) :=
    continuous_multiplication.comp (continuous_id.prodMk continuous_const)
  have hLift : Continuous lift := continuous_id.prodMk hMul
  have hEq : lift '' A = relativeFrameAngles e ⁻¹' {p} := by
    ext q
    constructor
    · rintro ⟨U, hU, rfl⟩
      change (axis e U⁻¹, U⁻¹ * (U * p.2)) = p
      exact Prod.ext hU (by group)
    · intro hq
      change (axis e q.1⁻¹, q.1⁻¹ * q.2) = p at hq
      refine ⟨q.1, congrArg Prod.fst hq, Prod.ext rfl ?_⟩
      change q.1 * p.2 = q.2
      rw [← congrArg Prod.snd hq]
      group
  exact hEq ▸ hPath.image hLift

theorem relativeFrameAngles_surjective (e : UnitSpatialSphere) : Function.Surjective (relativeFrameAngles e) :=
  fun p => (isPathConnected_iff.mp (isPathConnected_relativeFrameAngles_fibre e p)).1

/-- A path in an open relative-angle set lifts between any two specified
labelled frames over its endpoints, inside the same inverse-image set. -/
theorem joinedIn_lift_relativeFrameAngles (e : UnitSpatialSphere) {A : Set (UnitSpatialSphere × SpatialSO3)}
    (hA : IsOpen A) {u v : SpatialSO3 × SpatialSO3}
    (h : JoinedIn A (relativeFrameAngles e u) (relativeFrameAngles e v)) :
    JoinedIn (relativeFrameAngles e ⁻¹' A) u v := by
  let C := pathComponentIn A (relativeFrameAngles e u)
  have hOpen : IsOpen C := hA.pathComponentIn _
  have hConn : IsPathConnected C := isPathConnected_pathComponentIn h.mem.1
  have hLift : IsPathConnected (relativeFrameAngles e ⁻¹' C) :=
    isPathConnected_preimage_of_openProjection (continuous_relativeFrameAngles e)
      (isOpenMap_relativeFrameAngles e) hOpen hConn
      (fun p _ => (isPathConnected_relativeFrameAngles_fibre e p).isConnected)
  exact (hLift.joinedIn u (mem_pathComponentIn_self h.mem.1) v h).mono
    (preimage_mono pathComponentIn_subset)

/-- Lift two strict arcs of relative orientations and then join at a common
large physical separation, preserving the prescribed radii and labelled
frames at both endpoints. -/
theorem joinedIn_lift_relativeMultipoleBounds_at_fixed_endpoints
    {X : Type*} [TopologicalSpace X] {L : ℝ} (e : UnitSpatialSphere)
    (realize : Ici L × (SpatialSO3 × SpatialSO3) → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D : ℝ) {a b : SpatialSO3 × SpatialSO3} {w : UnitSpatialSphere × SpatialSO3}
    {H P : UnitSpatialSphere × SpatialSO3 → ℝ} (hH : Continuous H) (hP : Continuous P)
    (left : JoinedIn {q | H q < 0} (relativeFrameAngles e a) w)
    (right : JoinedIn {q | P q < 0} w (relativeFrameAngles e b))
    (C₁ C₂ : ℝ) (k₁ k₂ : ℕ)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ q,
      r.val ^ k₁ * (E (realize (r, q)) - D) ≤ H (relativeFrameAngles e q) + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ q,
      r.val ^ k₂ * (E (realize (r, q)) - D) ≤ P (relativeFrameAngles e q) + C₂ / r.val)
    (r₀ r₁ : Ici L)
    (hRay₀ : ∀ r : Ici L, r₀.val ≤ r.val → E (realize (r, a)) < D)
    (hRay₁ : ∀ r : Ici L, r₁.val ≤ r.val → E (realize (r, b)) < D) :
    JoinedIn {x | E x < D} (realize (r₀, a)) (realize (r₁, b)) := by
  obtain ⟨v, rfl⟩ := relativeFrameAngles_surjective e w
  have hLeft := joinedIn_lift_relativeFrameAngles e (isOpen_lt hH continuous_const) left
  have hRight := joinedIn_lift_relativeFrameAngles e (isOpen_lt hP continuous_const) right
  exact joinedIn_lift_of_multipoleBounds_at_fixed_endpoints realize hRealize E D
    (hH.comp (continuous_relativeFrameAngles e)) (hP.comp (continuous_relativeFrameAngles e))
    hLeft hRight C₁ C₂ k₁ k₂ hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Isomerization.SpatialSO3
