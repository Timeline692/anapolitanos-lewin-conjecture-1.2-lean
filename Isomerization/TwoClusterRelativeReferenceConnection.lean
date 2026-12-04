import Isomerization.TwoClusterBoundaryShellPatch

open Filter Set

noncomputable section
namespace Isomerization

open private anchor_energy_connection anchorConfiguration_translate_eq
  from Isomerization.TwoClusterBoundaryShellPatch in
set_option maxHeartbeats 2000000 in
/-- A single chart reference that is reached from some member of every
divergent strict sequence supplies the uniform fixed-shape connection
needed by the boundary shell splice. -/
theorem exists_twoCluster_fixedShape_connection_of_sequential_reference
    (m : Molecule) (i : Fin m.nuclei) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (L : ℝ)
    (F : Spatial → Configuration m)
    (hLayout : ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a))
    (c : ℝ) (reference : Configuration m)
    (hSequential : ∀ entry : ℕ → Spatial, Tendsto (fun j => ‖entry j‖) atTop atTop →
      (∀ j, groundEnergy m (F (entry j)) < c) →
      ∃ j, JoinedIn {W | groundEnergy m W < c} (F (entry j)) reference) :
    ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
      R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
      groundEnergy m Y < c → groundEnergy m W < c →
      JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ c}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  have hEventually : ∃ R : ℝ, ∀ y : Spatial, R ≤ ‖y‖ → groundEnergy m (F y) < c →
      JoinedIn {W | groundEnergy m W < c} (F y) reference := by
    by_contra! hNo
    choose entry hRad hBelow hBad using fun j : ℕ => hNo (j : ℝ)
    have hFar : Tendsto (fun j => ‖entry j‖) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact eventually_atTop.2 ⟨N, fun j hj => hN.trans ((Nat.cast_le.mpr hj).trans (hRad j))⟩
    obtain ⟨j, hj⟩ := hSequential entry hFar hBelow
    exact hBad j hj
  obtain ⟨A, hA⟩ := hEventually
  let R := max (L + 1) A
  refine ⟨R, fun Y W cY cW hRY hRW hY hW hEY hEW => ?_⟩
  let y := cY true - cY false
  let w := cW true - cW false
  have hy : R ≤ ‖y‖ := hRY.trans_eq (dist_eq_norm _ _)
  have hw : R ≤ ‖w‖ := hRW.trans_eq (dist_eq_norm _ _)
  have hL : L < R := (lt_add_one L).trans_le (le_max_left _ _)
  have hYEq := eq_translate_of_twoClusterRelativeLayout m ν Q Y (F y) cY rfl hY
    (hLayout y (hL.trans_le hy))
  have hWEq := eq_translate_of_twoClusterRelativeLayout m ν Q W (F w) cW rfl hW
    (hLayout w (hL.trans_le hw))
  rw [hYEq, groundEnergy_translate] at hEY
  rw [hWEq, groundEnergy_translate] at hEW
  have hJoin := (hA y ((le_max_right _ _).trans hy) hEY).trans
    (hA w ((le_max_right _ _).trans hw) hEW).symm
  rw [hYEq, hWEq, anchorConfiguration_translate_eq, anchorConfiguration_translate_eq]
  exact anchor_energy_connection i (hJoin.mono (fun X h =>
    show groundEnergy m X ≤ c from (show groundEnergy m X < c from h).le))

end Isomerization
