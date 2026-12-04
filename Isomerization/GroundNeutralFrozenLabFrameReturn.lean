import Isomerization.GroundNeutralFrozenQuinticEnergyReturn

open Metric Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private joinedIn_lift_of_strictRadialRay from Isomerization.AngularSublevelLift in
set_option maxHeartbeats 2600000 in
/-- Align a cap ray by a common rotation, lift two intersecting negative
angular arcs at large separation, and descend the fixed reference ray. -/
theorem joinedIn_groundFrozenReference_of_labFrameArcs
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L₀ L : ℝ}
    (Y : Spatial → Configuration m)
    (hShape : ∀ y, L₀ < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hF : Continuous F)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (F p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ T B₁ : ℝ) (k₁ k₂ : ℕ) (a : Configuration m)
    (e₀ lab : UnitSpatialSphere) (V : SpatialSO3) (hV : axis e₀ V = lab) (U₁ : Frames)
    {H P : Frames → ℝ} (hH : Continuous H) (hP : Continuous P)
    {W : Frames} (hLeft : JoinedIn {U | H U < 0} (V, V) W)
    (hRight : JoinedIn {U | P U < 0} W U₁)
    (hAnchor : ∀ r > T, JoinedIn {Q | groundEnergy m Q < D} a (Y (r • e₀.val)))
    (hBound₁ : ∀ r : Ici L, B₁ ≤ r.val → 1 ≤ r.val → ∀ U,
      r.val ^ k₁ * (groundEnergy m (F (r, (lab, U))) - D) ≤ H U + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ k₂ * (groundEnergy m (F (r, (lab, U))) - D) ≤ P U + C₂ / r.val)
    (r₁ : Ici L) (hr₁ : 1 ≤ r₁.val) (hEndpoint₁ : P U₁ + C₂ / r₁.val < 0) :
    JoinedIn {Q | groundEnergy m Q < D} a (F (r₁, (lab, U₁))) := by
  let L' := max L B₁
  let incl (r : Ici L') : Ici L := ⟨r.val, (le_max_left L B₁).trans r.property⟩
  let ref (p : Ici L × Frames) := F (p.1, (lab, p.2))
  have hRef : Continuous ref := hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  let G (p : Ici L' × Frames) := ref (incl p.1, p.2)
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hG : Continuous G := hRef.comp ((hIncl.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R, hR⟩ := exists_gt (max (max L' L₀) (max (max T 1) r₁.val))
  have hRL : L' < R := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hRL₀ : L₀ < R := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hR)
  have hRT : T < R :=
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hR))
  have hR₁ : 1 < R :=
    (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hR))
  have hRr₁ : r₁.val ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR.le)
  let r₀ : Ici L' := ⟨R, hRL.le⟩
  have hEntry (r : Ici L') (hr : R ≤ r.val) :
      JoinedIn {Q | groundEnergy m Q < D} a (G (r, (V, V))) := by
    have hPos : 0 ≤ r.val := zero_le_one.trans (hR₁.le.trans hr)
    have hNorm : ‖r.val • e₀.val‖ = r.val := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp e₀.property, mul_one, Real.norm_of_nonneg hPos]
    have hIdentity := twoClusterDirectionalRigidLayout_eq_relative_at_identity m ν Z Y hShape F hLayout
      (incl r) e₀ (hNorm.symm ▸ hRL₀.trans_le hr)
    have hRotate := twoClusterDirectionalRigidLayout_commonRotation m ν Z F hLayout (incl r) e₀ (1, 1) V
    simp only [hV, mul_one, hIdentity] at hRotate
    have hStart := hAnchor r.val (hRT.trans_le hr)
    change JoinedIn {Q | groundEnergy m Q < D} a (F (incl r, (lab, (V, V))))
    rw [hRotate]
    exact hStart.trans (joinedIn_groundEnergy_of_commonSpatialRotation m _ V hStart.target_mem)
  have hRay := strictRadialRay_of_endpoint_powerBound
    (fun r => groundEnergy m (ref (r, U₁))) D (P U₁) C₂ k₂ hRight.target_mem hr₁ hEndpoint₁
    (fun r hr => hBound₂ r hr U₁)
  have hPlay := joinedIn_lift_of_multipoleBounds_at_fixed_endpoints G hG (groundEnergy m) D
    hH hP hLeft hRight C₁ C₂ k₁ k₂
    (fun r hr U => hBound₁ (incl r) ((le_max_right _ _).trans r.property) hr U)
    (fun r hr U => hBound₂ (incl r) hr U) r₀ r₀
    (fun r hr => (hEntry r hr).target_mem)
    (fun r hr => hRay (incl r) (hRr₁.trans hr))
  have hBack := joinedIn_lift_of_strictRadialRay ref hRef (groundEnergy m) D U₁ r₁ (incl r₀) hRr₁ hRay
  exact (hEntry r₀ le_rfl).trans (hPlay.trans hBack.symm)

end Isomerization
