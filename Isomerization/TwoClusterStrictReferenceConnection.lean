import Isomerization.TwoClusterRelativeReferenceConnection
import Isomerization.ClosePairSpectatorExteriorPath

open Filter Metric Set

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The unanchored strict connection is the version that can retain a
positive energy allowance for additional distant fragments. -/
def TwoClusterStrictFixedShapeConnection (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (E : ℝ) : Prop :=
  ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
    R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
    (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
    (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
    groundEnergy m Y < E → groundEnergy m W < E → JoinedIn {Z | groundEnergy m Z < E} Y W

open private anchor_energy_connection from Isomerization.TwoClusterBoundaryShellPatch in
/-- A strict fixed-shape connection gives the anchored closed
connection used by the two-fragment boundary shell. -/
theorem TwoClusterStrictFixedShapeConnection.anchored_closed
    {m : Molecule} {ν : Fin m.nuclei → Bool} {Q : ∀ a, Configuration (nuclearFragment m ν a)} {E : ℝ}
    (h : TwoClusterStrictFixedShapeConnection m ν Q E) (i : Fin m.nuclei) :
    ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
      R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
      groundEnergy m Y < E → groundEnergy m W < E →
      JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ E}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun Y W cY cW hRY hRW hY hW hEY hEW => ?_⟩
  have hJoin := hR Y W cY cW hRY hRW hY hW hEY hEW
  exact anchor_energy_connection i (hJoin.mono (fun Z hZ =>
    show groundEnergy m Z ≤ E from (show groundEnergy m Z < E from hZ).le))

private theorem joinedIn_strictCoulombSublevel_translate {m : Molecule} {E : ℝ}
    (Y : Configuration m) (a : Spatial) (hY : groundEnergy m Y < E) :
    JoinedIn {Z | groundEnergy m Z < E} Y (translate m a Y) := by
  let f (t : ℝ) := translate m (t • a) Y
  have hf : Continuous f := continuous_translate (continuous_id.smul continuous_const) continuous_const
  refine JoinedIn.ofLine hf.continuousOn ?_ ?_ ?_
  · apply Subtype.ext
    funext j
    change Y.val j + (0 : ℝ) • a = Y.val j
    simp
  · simp only [f, one_smul]
  · rintro _ ⟨t, _, rfl⟩
    change groundEnergy m (translate m (t • a) Y) < E
    simpa only [groundEnergy_translate] using hY

/-- A common strict relative-chart reference reached from one member
of every divergent strict sequence supplies the unanchored strict
connection, including any translations of the original placements. -/
theorem exists_twoCluster_strict_fixedShape_connection_of_sequential_reference
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (L : ℝ)
    (F : Spatial → Configuration m)
    (hLayout : ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a))
    (E : ℝ) (reference : Configuration m)
    (hSequential : ∀ entry : ℕ → Spatial, Tendsto (fun j => ‖entry j‖) atTop atTop →
      (∀ j, groundEnergy m (F (entry j)) < E) →
      ∃ j, JoinedIn {W | groundEnergy m W < E} (F (entry j)) reference) :
    TwoClusterStrictFixedShapeConnection m ν Q E := by
  have hEventually : ∃ R : ℝ, ∀ y : Spatial, R ≤ ‖y‖ → groundEnergy m (F y) < E →
      JoinedIn {W | groundEnergy m W < E} (F y) reference := by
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
  have hLR : L < R := (lt_add_one L).trans_le (le_max_left _ _)
  have hYEq := eq_translate_of_twoClusterRelativeLayout m ν Q Y (F y) cY rfl hY
    (hLayout y (hLR.trans_le hy))
  have hWEq := eq_translate_of_twoClusterRelativeLayout m ν Q W (F w) cW rfl hW
    (hLayout w (hLR.trans_le hw))
  rw [hYEq, groundEnergy_translate] at hEY
  rw [hWEq, groundEnergy_translate] at hEW
  have hJoin := (hA y ((le_max_right _ _).trans hy) hEY).trans
    (hA w ((le_max_right _ _).trans hw) hEW).symm
  rw [hYEq, hWEq]
  exact ((joinedIn_strictCoulombSublevel_translate (F y) _ hEY).symm.trans hJoin).trans
    (joinedIn_strictCoulombSublevel_translate (F w) _ hEW)

/-- A uniform strict exterior upper bound suffices for a strict
fixed-shape two-fragment connection, by a relative exterior path. -/
theorem exists_twoCluster_strict_fixedShape_connection_of_uniform_exterior
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m) (E R₀ : ℝ)
    (hUpper : ∀ Y : Configuration m, ∀ c : Bool → Spatial,
      R₀ ≤ dist (c true) (c false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      groundEnergy m Y < E) : TwoClusterStrictFixedShapeConnection m ν Q E := by
  obtain ⟨L, hL, F, hF, hLayout⟩ := exists_twoClusterRelativeLayout m ν Q base
  let R := max R₀ (L + 1)
  have hPos : 0 < R := hL.trans ((lt_add_one L).trans_le (le_max_right _ _))
  obtain ⟨a, ha⟩ := exists_norm_eq Spatial hPos.le
  apply exists_twoCluster_strict_fixedShape_connection_of_sequential_reference m ν Q L F hLayout E (F a)
  intro entry hFar _
  obtain ⟨j, hj⟩ := (hFar.eventually (eventually_ge_atTop R)).exists
  have hLr : L < R := (lt_add_one L).trans_le (le_max_right _ _)
  have h := joinedIn_spatial_exterior (0 : Spatial) hPos
    (by simpa only [dist_zero_right] using hj : R ≤ dist (entry j) 0)
    (by rw [dist_zero_right, ha] : R ≤ dist a 0)
  refine ⟨j, (h.map_continuousOn (hF.mono ?_)).mono ?_⟩
  · exact fun b hb => hLr.trans_le ((dist_zero_right b) ▸ hb)
  · rintro _ ⟨b, hb, rfl⟩
    have hb' : R ≤ ‖b‖ := (dist_zero_right b) ▸ hb
    apply hUpper (F b) (twoClusterRelativeCentre b)
    · simpa only [twoClusterRelativeCentre, if_true, if_false, Bool.false_eq_true, dist_zero_right] using
        (le_max_left _ _).trans hb'
    · exact hLayout b (hLr.trans_le hb')

end Isomerization
