import Isomerization.ExteriorComponentDescent
import Isomerization.ClosePairSpectatorExteriorPath

open Metric Set

noncomputable section
namespace Isomerization

/-- A strict physical-space component of an exterior potential without
local minima reaches an inner sphere. The potential tends to a finite
threshold and has strictly subthreshold witnesses at arbitrarily large
radii. The ambient level is allowed to be above that threshold. -/
theorem strict_spatialExterior_reaches_sphere_of_threshold
    {f : Spatial → ℝ} {s ρ c D : ℝ} (hs : 0 ≤ s) (hρ : s < ρ)
    (hf : ContinuousOn f {y | s < ‖y‖})
    (hMin : ∀ y, s < ‖y‖ → ¬ IsLocalMin f y)
    (hLimit : ∀ ε > 0, ∃ R, ∀ y, R ≤ ‖y‖ → |f y - D| < ε)
    (hBelow : ∀ R : ℝ, ∃ y, R ≤ ‖y‖ ∧ f y < D)
    {x : Spatial} (hx : ρ < ‖x‖) (hEntry : f x < c) :
    ∃ y, ‖y‖ = ρ ∧ JoinedIn ({z | s < ‖z‖} ∩ {z | f z < c}) x y := by
  let O := {y : Spatial | s < ‖y‖}
  let U := O ∩ {y | f y < c}
  have hBelowLevel {w : Spatial} (hw : ρ < ‖w‖) (hwD : f w < D) (hwc : f w < c) :
      ∃ y, ‖y‖ = ρ ∧ JoinedIn U w y := by
    let h := (f w + min D c) / 2
    have hMinLevel := lt_min hwD hwc
    have hwh : f w < h := by dsimp only [h]; linarith only [hMinLevel]
    have hDc : h < min D c := by dsimp only [h]; linarith only [hMinLevel]
    have hD : h < D := hDc.trans_le (min_le_left _ _)
    have hc : h < c := hDc.trans_le (min_le_right _ _)
    obtain ⟨R, hR⟩ := hLimit (D - h) (sub_pos.mpr hD)
    have hOutside : ∃ R, ∀ y : Spatial, R ≤ dist y 0 → h ≤ f y := by
      refine ⟨R, ?_⟩
      intro y hy
      have hE := (abs_lt.mp (hR y (by simpa only [dist_zero_right] using hy))).1
      linarith only [hE]
    obtain ⟨y, hAt, hPath⟩ := strict_exteriorComponent_reaches_sphere (x := (0 : Spatial))
      (by simpa only [dist_zero_right] using hf)
      (by simpa only [dist_zero_right] using hMin)
      hOutside hρ (by simpa only [dist_zero_right] using hw) hwh
    refine ⟨y, by simpa only [dist_zero_right] using hAt, hPath.mono ?_⟩
    intro z hz
    exact ⟨by simpa only [dist_zero_right] using hz.1, hz.2.trans hc⟩
  by_cases hxD : f x < D
  · exact hBelowLevel hx hxD hEntry
  have hDc : D < c := (le_of_not_gt hxD).trans_lt hEntry
  have hxU : x ∈ U := ⟨hρ.trans hx, hEntry⟩
  let C := pathComponentIn U x
  by_cases hInner : ∃ y ∈ C, ‖y‖ < ρ
  · obtain ⟨w, hw, hwρ⟩ := hInner
    have hConn : IsPathConnected ((fun y : Spatial => ‖y‖) '' C) :=
      (isPathConnected_pathComponentIn hxU).image continuous_norm
    have hAt : ρ ∈ ((fun y : Spatial => ‖y‖) '' C) :=
      hConn.isConnected.isPreconnected.ordConnected.out ⟨w, hw, rfl⟩
        ⟨x, mem_pathComponentIn_self hxU, rfl⟩ ⟨hwρ.le, hx.le⟩
    obtain ⟨y, hy, hyρ⟩ := hAt
    exact ⟨y, hyρ, hy⟩
  have hLarge : ∀ R : ℝ, ∃ y ∈ C, R < ‖y‖ := by
    intro R
    by_contra! hBound
    have hOuter : closure C ⊆ closedBall (0 : Spatial) R := closure_minimal
      (fun y hy => by simpa only [mem_closedBall, dist_zero_right] using hBound y hy) isClosed_closedBall
    have hInnerClosed : closure C ⊆ {y | ρ ≤ ‖y‖} := closure_minimal
      (fun y hy => le_of_not_gt (fun h => hInner ⟨y, hy, h⟩)) (isClosed_le continuous_const continuous_norm)
    have hOpen : IsOpen O := isOpen_lt continuous_const continuous_norm
    obtain ⟨y, hy, hLocal⟩ := strict_component_has_localMin_of_compact_closure hOpen hf hxU
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hOuter)
      (fun y hy => hρ.trans_le (hInnerClosed hy))
    exact hMin y hy hLocal
  obtain ⟨R, hR⟩ := hLimit (c - D) (sub_pos.mpr hDc)
  let S := max R (ρ + 1)
  have hρS : ρ < S := (lt_add_one ρ).trans_le (le_max_right _ _)
  have hS : 0 < S := (hs.trans_lt hρ).trans hρS
  obtain ⟨u, hu, huS⟩ := hLarge S
  obtain ⟨w, hwS, hwD⟩ := hBelow S
  have hPath : JoinedIn {z : Spatial | S ≤ dist z 0} u w :=
    joinedIn_spatial_exterior 0 hS (by simpa only [dist_zero_right] using huS.le)
      (by simpa only [dist_zero_right] using hwS)
  have hPathU : JoinedIn U u w := hPath.mono fun z hz => by
    change S ≤ dist z 0 at hz
    rw [dist_zero_right] at hz
    have hE := (abs_lt.mp (hR z ((le_max_left _ _).trans hz))).2
    change s < ‖z‖ ∧ f z < c
    exact ⟨hρ.trans (hρS.trans_le hz), by linarith only [hE]⟩
  obtain ⟨y, hy, hFromW⟩ := hBelowLevel (hρS.trans_le hwS) hwD (hwD.trans hDc)
  exact ⟨y, hy, (show JoinedIn U x u from hu).trans (hPathU.trans hFromW)⟩

end Isomerization
