import Isomerization.AngularSublevelLift
import Isomerization.RigidTwoClusterLayout
import Isomerization.SpatialSO3Topology
import Mathlib.Analysis.NormedSpace.Connected

open Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

theorem pathConnectedSpace_unitSpatialSphere : PathConnectedSpace UnitSpatialSphere := by
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by
      rw [finrank_euclideanSpace_fin]
      decide)
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hRank (0 : Spatial) (by norm_num : (0 : ℝ) ≤ 1))

private theorem isPathConnected_univ_spatialRotations : IsPathConnected (univ : Set SpatialSO3) := by
  letI : PathConnectedSpace UnitSpatialSphere := pathConnectedSpace_unitSpatialSphere
  have hPath := isPathConnected_preimage_of_openProjection (continuous_axis thirdAxis)
    (isOpenMap_axis thirdAxis) isOpen_univ (isPathConnected_univ : IsPathConnected (univ : Set UnitSpatialSphere))
    (fun e _ => (isPathConnected_axis_fibre thirdAxis e).isConnected)
  simpa only [preimage_univ] using hPath

theorem pathConnectedSpace_spatialSO3 : PathConnectedSpace SpatialSO3 :=
  pathConnectedSpace_iff_univ.mpr isPathConnected_univ_spatialRotations

set_option maxHeartbeats 1500000 in
/-- Common proper rotations connect two full labelled configurations
at constant actual ground energy. -/
theorem joinedIn_groundEnergy_of_commonSpatialRotation
    (m : Molecule) (W : Configuration m) (V : SpatialSO3)
    {D : ℝ} (hW : groundEnergy m W < D) :
    JoinedIn {Y | groundEnergy m Y < D} W (rotateConfiguration m V.toIsometry W) := by
  let F (U : SpatialSO3) : Configuration m :=
    ⟨fun j => U.toIsometry (W.val j), U.toIsometry.injective.comp W.property⟩
  have hCoord (j : Fin m.nuclei) : Continuous (fun U : SpatialSO3 => U.toIsometry (W.val j)) := by
    change Continuous ((fun q : SpatialSO3 × Spatial => q.1.toIsometry q.2) ∘ (fun U => (U, W.val j)))
    exact SpatialSO3.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hCont : Continuous F := (continuous_pi hCoord).subtype_mk _
  have hF (U : SpatialSO3) : F U = rotateConfiguration m U.toIsometry W := rfl
  have hStart : F 1 = W := by
    apply Subtype.ext
    funext j
    change (toIsometry 1) (W.val j) = W.val j
    rw [toIsometry_one]
    rfl
  have hEnergy (U : SpatialSO3) : groundEnergy m (F U) < D := by
    rwa [hF, ← fragmentGroundEnergy_neutral, fragmentGroundEnergy_rotate, fragmentGroundEnergy_neutral]
  have hPath := isPathConnected_univ_spatialRotations.joinedIn (1 : SpatialSO3) (mem_univ _) V (mem_univ _)
  have hLift : JoinedIn {Q : Configuration m | groundEnergy m Q < D} (F 1) (F V) :=
    (hPath.map hCont).mono (fun _ ⟨U, _, he⟩ => he ▸ hEnergy U)
  rwa [hStart, hF V] at hLift

set_option maxHeartbeats 1800000 in
/-- Join a frozen-direction slice to a prescribed product-reference ray
at inverse-sixth reference order. At the shared radius the separating line is
aligned by rotating the full molecule at constant energy, with the
labels and both physical frames retained. -/
theorem joinedIn_groundQuinticReference_at_fixed_endpoints
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (U₀ U₁ : Frames) (e₀ e₁ : UnitSpatialSphere)
    {H : UnitSpatialSphere → ℝ} {P : Frames → ℝ}
    (hH : Continuous H) (hP : Continuous P) (hConnected : IsPathConnected {U | P U < 0})
    {e : UnitSpatialSphere} (hArc : JoinedIn {a | H a < 0} e₀ e)
    (V : SpatialSO3) (hV : axis e V = e₁)
    (hCross : P (V * U₀.1, V * U₀.2) < 0) (hRef : P U₁ < 0)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ a,
      r.val ^ k₁ * (groundEnergy m (Y (r, (a, U₀))) - D) ≤ H a + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, (e₁, U))) - D) ≤ P U + C₂ / r.val)
    (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val)
    (hEndpoint₀ : H e₀ + C₁ / r₀.val < 0) (hEndpoint₁ : P U₁ + C₂ / r₁.val < 0) :
    JoinedIn {Q : Configuration m | groundEnergy m Q < D}
      (Y (r₀, (e₀, U₀))) (Y (r₁, (e₁, U₁))) := by
  let F (p : Ici L × UnitSpatialSphere) := Y (p.1, (p.2, U₀))
  let G (p : Ici L × Frames) := Y (p.1, (e₁, p.2))
  have hF : Continuous F := hY.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hG : Continuous G := hY.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hMeet (r : Ici L) (hU : F (r, e) ∈ {Q | groundEnergy m Q < D}) :
      JoinedIn {Q | groundEnergy m Q < D} (F (r, e)) (G (r, (V * U₀.1, V * U₀.2))) := by
    have hRotate := twoClusterDirectionalRigidLayout_commonRotation m ν Z Y hLayout r e U₀ V
    rw [hV] at hRotate
    change G (r, (V * U₀.1, V * U₀.2)) = rotateConfiguration m V.toIsometry (F (r, e)) at hRotate
    rw [hRotate]
    exact joinedIn_groundEnergy_of_commonSpatialRotation m _ V hU
  have hRight := hConnected.joinedIn (V * U₀.1, V * U₀.2) hCross U₁ hRef
  have hRay₀ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (F (r, e₀)))
    D (H e₀) C₁ k₁ hArc.source_mem hr₀ hEndpoint₀ (fun r hr => hBound₁ r hr e₀)
  have hRay₁ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (G (r, U₁)))
    D (P U₁) C₂ 6 hRef hr₁ hEndpoint₁ (fun r hr => hBound₂ r hr U₁)
  exact joinedIn_splice_of_multipoleBounds_at_fixed_endpoints F hF G hG (groundEnergy m) D
    hH hP hArc hRight hMeet C₁ C₂ k₁ 6 hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Isomerization
