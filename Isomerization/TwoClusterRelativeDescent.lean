import Isomerization.TwoClusterRelativeLayout
import Isomerization.GroundFragmentTranslationSixthOrderExit

open Metric Set
open scoped unitInterval

noncomputable section
namespace Isomerization

set_option maxHeartbeats 6000000 in
/-- Actual rigid descent projects to the anchored relative-centre chart.
It gives a precise strict descent path from the closed entrance level
within every prescribed small exterior neighbourhood. -/
theorem uniform_twoClusterRelative_groundEnergy_descent_on_compact
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ Q ∈ K, ∀ {L : ℝ} (F : Spatial → Configuration m),
      (∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
        translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a)) →
      ∀ x, R ≤ ‖x‖ → L < ‖x‖ → ∀ ε > 0,
      ∃ (z : Spatial) (p : Path x z),
        (∀ t, L < ‖p t‖ ∧ dist (p t) x < ε) ∧
        ∀ t : I, 0 < (t : ℝ) → groundEnergy m (F (p t)) < groundEnergy m (F x) := by
  obtain ⟨R, _, hR, _, hExit⟩ :=
    uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact m ν hν hn hK hne
  refine ⟨R, hR, ?_⟩
  intro Q hQ L F hF x hx hxL ε hε
  let r := ‖x‖
  let η := min ε (r - L)
  have hr : 0 < r := zero_lt_one.trans_le (hR.trans hx)
  have hη : 0 < η := lt_min hε (sub_pos.mpr hxL)
  let ρ := min (1 / 16) (η / (4 * r))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρsmall : 2 * (ρ * r) < η := by
    have h₁ : ρ ≤ η / (4 * r) := min_le_right _ _
    have h₂ := (le_div_iff₀ (by positivity : 0 < 4 * r)).mp h₁
    nlinarith only [h₂, hη]
  let c := twoClusterRelativeCentre x
  have hCentres (a b : Bool) (hab : a ≠ b) : r ≤ dist (c a) (c b) :=
    (dist_twoClusterRelativeCentre x hab).ge
  have hClosest : ∃ a b : Bool, a ≠ b ∧ dist (c a) (c b) = r :=
    ⟨false, true, Bool.false_ne_true, dist_twoClusterRelativeCentre x Bool.false_ne_true⟩
  obtain ⟨hSep, y, _, _, displacement, configuration, hDisplacement, hLayout, _, hDrop⟩ :=
    hExit r hx ρ hρ (min_le_left _ _) Q hQ (F x) c (hF x hxL) hCentres hClosest
  let T (v : FragmentDisplacements Bool) :=
    x + fragmentBlockDisplacement v true - fragmentBlockDisplacement v false
  have hT : Continuous T := (continuous_const.add (continuous_fragmentBlockDisplacement true)).sub
    (continuous_fragmentBlockDisplacement false)
  have hZero (a : Bool) : fragmentBlockDisplacement (0 : FragmentDisplacements Bool) a = 0 := by
    ext j
    rfl
  have hStart : x = T 0 := by simp only [T, hZero, add_zero, sub_zero]
  let p : Path x (T y) := (displacement.map hT).cast hStart rfl
  have hp (t : I) : p t = T (displacement t) := rfl
  have hNear (t : I) : dist (p t) x < η := by
    rw [hp, dist_eq_norm, show T (displacement t) - x =
      fragmentBlockDisplacement (displacement t) true -
        fragmentBlockDisplacement (displacement t) false by dsimp only [T]; abel]
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_fragmentBlockDisplacement_le _ true).trans (hDisplacement t))
        ((norm_fragmentBlockDisplacement_le _ false).trans (hDisplacement t)))).trans_lt
          ((two_mul _).symm.trans_lt hρsmall)
  have hOut (t : I) : L < ‖p t‖ := by
    have hTriangle := dist_triangle x (p t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm x (p t)] at hTriangle
    have h := (hNear t).trans_le (min_le_right _ _)
    change dist (p t) x < r - L at h
    change r ≤ _ at hTriangle
    linarith only [hTriangle, h]
  refine ⟨T y, p, fun t => ⟨hOut t, (hNear t).trans_le (min_le_left _ _)⟩, ?_⟩
  intro t ht
  let c' (a : Bool) := c a + fragmentBlockDisplacement (displacement t) a
  have hBall : displacement t ∈ ball (0 : FragmentDisplacements Bool) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right]
    exact (hDisplacement t).trans_lt (by nlinarith only [mul_pos hρ hr])
  have hConfigApply (a : Bool) : nuclearFragmentConfiguration m (configuration t) ν a =
      translate (nuclearFragment m ν a) (c' a) (Q a) := by
    rw [hLayout t]
    exact nuclearFragmentConfiguration_fragmentTranslatedConfiguration (F x) ν c Q (hF x hxL) hSep hBall a
  have hpRel : p t = c' true - c' false := by
    simp only [hp, T, c', c, twoClusterRelativeCentre, Bool.false_eq_true, if_false, if_true, zero_add]
  have hEq := eq_translate_of_twoClusterRelativeLayout m ν Q (configuration t) (F (p t)) c'
    hpRel hConfigApply (hF (p t) (hOut t))
  have hEnergy : groundEnergy m (configuration t) = groundEnergy m (F (p t)) := by
    rw [hEq, groundEnergy_translate]
  rw [← hEnergy]
  exact hDrop t ht

end Isomerization
