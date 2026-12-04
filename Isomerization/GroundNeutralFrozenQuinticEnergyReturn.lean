import Isomerization.GroundQuinticEnergyReturn
import Isomerization.TwoClusterRelativeLayout

open Metric Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

/-- At the identity frames the rigid chart and the unrotated relative-centre
chart describe exactly the same labelled nuclei. -/
theorem twoClusterDirectionalRigidLayout_eq_relative_at_identity
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L₀ L : ℝ}
    (Y : Spatial → Configuration m)
    (hShape : ∀ y, L₀ < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (F p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (r : Ici L) (e : UnitSpatialSphere) (hr : L₀ < ‖r.val • e.val‖) :
    F (r, (e, (1, 1))) = Y (r.val • e.val) := by
  let c := twoClusterCentre e r.val
  have hSep : r.val • e.val = c true - c false := by
    simp only [c, twoClusterCentre, if_true, Bool.false_eq_true, if_false, sub_zero]
  have hRot (a : Bool) :
      rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation (1, 1) a).toIsometry (Z a) = Z a := by
    have h : twoClusterRotation (1, 1) a = 1 := by cases a <;> rfl
    rw [h, toIsometry_one]
    apply Subtype.ext
    rfl
  have hF (a : Bool) : nuclearFragmentConfiguration m (F (r, (e, (1, 1)))) ν a =
      translate (nuclearFragment m ν a) (c a) (Z a) := by
    simpa only [c, hRot] using hLayout (r, (e, (1, 1))) a
  have hEqual := eq_translate_of_twoClusterRelativeLayout m ν Z
    (F (r, (e, (1, 1)))) (Y (r.val • e.val)) c hSep hF (hShape _ hr)
  have hZero : translate m 0 (Y (r.val • e.val)) = Y (r.val • e.val) := by
    apply Subtype.ext
    funext j
    exact add_zero _
  simpa only [c, twoClusterCentre, Bool.false_eq_true, if_false, hZero] using hEqual

/-- Normalize an upper bound from one fixed Rayleigh trial using its uniform
directional profile. -/
theorem groundEnergy_directionalLayout_normalized_upper_of_frozenRayleigh
    {m : Molecule} {L : ℝ}
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m)
    (D B : ℝ) (k : ℕ) (J : ℝ → UnitSpatialSphere → ℝ) (H : UnitSpatialSphere → ℝ)
    (hTrial : ∀ r : Ici L, 1 ≤ r.val → ∀ e,
      groundEnergy m (F (r, (e, (1, 1)))) - D ≤ J r.val e)
    (hProfile : ∀ r : ℝ, 1 ≤ r → ∀ e, |r ^ k * J r e - H e| ≤ B / r) :
    ∀ r : Ici L, 1 ≤ r.val → ∀ e,
      r.val ^ k * (groundEnergy m (F (r, (e, (1, 1)))) - D) ≤ H e + B / r.val := by
  intro r hr e
  exact (mul_le_mul_of_nonneg_left (hTrial r hr e) (pow_nonneg (zero_le_one.trans hr) k)).trans
    (by linarith only [(abs_le.mp (hProfile r.val hr e)).2])

set_option maxHeartbeats 2500000 in
/-- A strict direction arc of the frozen cap reaches the specified product
reference in the true Coulomb sublevel. The entrance radius is taken after
both the cap threshold and the frozen-state remainder constant are known. -/
theorem joinedIn_groundFrozenQuinticReference_of_directionArc
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L₀ L : ℝ}
    (Y : Spatial → Configuration m)
    (hShape : ∀ y, L₀ < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hF : Continuous F)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (F p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ T : ℝ) (k : ℕ) (a : Configuration m)
    (e₀ e₁ : UnitSpatialSphere) (U₁ : Frames)
    {H p : UnitSpatialSphere → ℝ} {P : Frames → ℝ}
    (hH : Continuous H) (hP : Continuous P) (hConnected : IsPathConnected {U | P U < 0})
    (hCov : ∀ e V, axis e V = e₁ → P (V, V) = p e)
    {e : UnitSpatialSphere} (hArc : JoinedIn {d | H d < 0} e₀ e)
    (hNeg : p e < 0) (hRef : P U₁ < 0)
    (hAnchor : ∀ r > T, JoinedIn {W | groundEnergy m W < D} a (Y (r • e₀.val)))
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ d,
      r.val ^ k * (groundEnergy m (F (r, (d, (1, 1)))) - D) ≤ H d + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (e₁, U))) - D) ≤ P U + C₂ / r.val)
    (r₁ : Ici L) (hr₁ : 1 ≤ r₁.val) (hEndpoint₁ : P U₁ + C₂ / r₁.val < 0) :
    JoinedIn {W : Configuration m | groundEnergy m W < D} a (F (r₁, (e₁, U₁))) := by
  have hNeg₀ : H e₀ < 0 := hArc.source_mem
  obtain ⟨R, hR⟩ := exists_gt (max (max L L₀) (max T (max 1 (C₁ / -H e₀))))
  have hRL : L < R := (le_max_left L L₀).trans_lt ((le_max_left _ _).trans_lt hR)
  have hRL₀ : L₀ < R := (le_max_right L L₀).trans_lt ((le_max_left _ _).trans_lt hR)
  have hRT : T < R := (le_max_left T _).trans_lt ((le_max_right _ _).trans_lt hR)
  have hRside := (le_max_right T _).trans_lt ((le_max_right (max L L₀) _).trans_lt hR)
  have hR₁ : 1 < R := (le_max_left (1 : ℝ) _).trans_lt hRside
  have hRerror : C₁ / -H e₀ < R := (le_max_right (1 : ℝ) _).trans_lt hRside
  have hRpos : 0 < R := zero_lt_one.trans hR₁
  have hError : C₁ / R < -H e₀ := (div_lt_iff₀ hRpos).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hNeg₀)).mp hRerror)
  let r₀ : Ici L := ⟨R, hRL.le⟩
  have hEndpoint₀ : H e₀ + C₁ / r₀.val < 0 := by
    change H e₀ + C₁ / R < 0
    linarith only [hError]
  have hNorm : ‖r₀.val • e₀.val‖ = R := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp e₀.property, mul_one]
    exact Real.norm_of_nonneg hRpos.le
  have hStart := twoClusterDirectionalRigidLayout_eq_relative_at_identity m ν Z Y hShape F hLayout
    r₀ e₀ (hNorm.symm ▸ hRL₀)
  obtain ⟨V, hV⟩ := axis_surjective e e₁
  have hCross : P (V * 1, V * 1) < 0 := by
    simpa only [mul_one] using (hCov e V hV).trans_lt hNeg
  have hReturn := joinedIn_groundQuinticReference_at_fixed_endpoints m ν Z F hF hLayout
    D C₁ C₂ k (1, 1) U₁ e₀ e₁ hH hP hConnected hArc V hV hCross hRef hBound₁ hBound₂
    r₀ r₁ hR₁.le hr₁ hEndpoint₀ hEndpoint₁
  rw [hStart] at hReturn
  exact (hAnchor R hRT).trans hReturn

open private joinedIn_lift_of_strictRadialRay from Isomerization.AngularSublevelLift in
set_option maxHeartbeats 2500000 in
/-- The frozen-state upper bound may start beyond a radius that depends on the
entrance sequence. Raise the radius for the angular connection, then follow
the fixed product-reference ray back to its original prescribed endpoint. -/
theorem joinedIn_groundFrozenQuinticReference_of_directionArc_after
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L₀ L : ℝ}
    (Y : Spatial → Configuration m)
    (hShape : ∀ y, L₀ < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hF : Continuous F)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (F p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ T B₁ : ℝ) (k : ℕ) (a : Configuration m)
    (e₀ e₁ : UnitSpatialSphere) (U₁ : Frames)
    {H p : UnitSpatialSphere → ℝ} {P : Frames → ℝ}
    (hH : Continuous H) (hP : Continuous P) (hConnected : IsPathConnected {U | P U < 0})
    (hCov : ∀ e V, axis e V = e₁ → P (V, V) = p e)
    {e : UnitSpatialSphere} (hArc : JoinedIn {d | H d < 0} e₀ e)
    (hNeg : p e < 0) (hRef : P U₁ < 0)
    (hAnchor : ∀ r > T, JoinedIn {W | groundEnergy m W < D} a (Y (r • e₀.val)))
    (hBound₁ : ∀ r : Ici L, B₁ ≤ r.val → 1 ≤ r.val → ∀ d,
      r.val ^ k * (groundEnergy m (F (r, (d, (1, 1)))) - D) ≤ H d + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (e₁, U))) - D) ≤ P U + C₂ / r.val)
    (r₁ : Ici L) (hr₁ : 1 ≤ r₁.val) (hEndpoint₁ : P U₁ + C₂ / r₁.val < 0) :
    JoinedIn {W : Configuration m | groundEnergy m W < D} a (F (r₁, (e₁, U₁))) := by
  let L' := max L B₁
  let incl (r : Ici L') : Ici L := ⟨r.val, (le_max_left L B₁).trans r.property⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  let G (q : Ici L' × (UnitSpatialSphere × Frames)) := F (incl q.1, q.2)
  have hG : Continuous G := hF.comp ((hIncl.comp continuous_fst).prodMk continuous_snd)
  let r₁' : Ici L' := ⟨max L' r₁.val, show L' ≤ max L' r₁.val from le_max_left L' r₁.val⟩
  have hLe : r₁.val ≤ (incl r₁').val := le_max_right _ _
  have hr₁' : 1 ≤ r₁'.val := hr₁.trans hLe
  have hEndpoint₁' : P U₁ + C₂ / r₁'.val < 0 := by
    by_cases hC : 0 ≤ C₂
    · exact (add_le_add_left (div_le_div_of_nonneg_left hC (zero_lt_one.trans_le hr₁) hLe)
        (P U₁)).trans_lt hEndpoint₁
    · exact add_neg_of_neg_of_nonpos hRef (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC)
        (zero_le_one.trans hr₁'))
  have hReturn := joinedIn_groundFrozenQuinticReference_of_directionArc m ν Z Y hShape
    G hG (fun q b => hLayout (incl q.1, q.2) b) D C₁ C₂ T k a e₀ e₁ U₁
    hH hP hConnected hCov hArc hNeg hRef hAnchor
    (fun r hr d => hBound₁ (incl r) ((le_max_right L B₁).trans r.property) hr d)
    (fun r hr U => hBound₂ (incl r) hr U) r₁' hr₁' hEndpoint₁'
  let ref (q : Ici L × Frames) := F (q.1, (e₁, q.2))
  have hRefCont : Continuous ref :=
    hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hRay := strictRadialRay_of_endpoint_powerBound
    (fun r => groundEnergy m (ref (r, U₁))) D (P U₁) C₂ 6 hRef hr₁ hEndpoint₁
    (fun r hr => hBound₂ r hr U₁)
  have hBack := joinedIn_lift_of_strictRadialRay ref hRefCont (groundEnergy m) D U₁ r₁ (incl r₁') hLe hRay
  exact hReturn.trans hBack.symm

end Isomerization
