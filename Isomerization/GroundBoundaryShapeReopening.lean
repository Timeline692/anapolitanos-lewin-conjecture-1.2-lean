import Isomerization.GroundBoundaryShapeSegment
import Isomerization.GroundFragmentTranslationSixthOrderExit

open Metric Set
open scoped unitInterval

noncomputable section
namespace Isomerization

open private pair_distance_le_add_nuclear_displacement from Isomerization.GroundBoundaryShapeSegment in
/-- Close target offsets can be installed at the same labelled centres
along a strict physical energy path with uniform nuclear separation. -/
theorem exists_uniform_groundEnergy_fixedCentres_shape_segment
    (m : Molecule) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ {A : Type*} (ν : Fin m.nuclei → A) (centres : A → Spatial)
      (q q' : Positions m.nuclei) (Y : Configuration m) (c : ℝ),
      (∀ i, Y.val i = q i + centres (ν i)) →
      (∀ i j, i ≠ j → s ≤ dist (Y.val i) (Y.val j)) →
      groundEnergy m Y ≤ c - δ → dist q q' < ε →
      ∃ (Z : Configuration m) (p : Path Y Z),
        (∀ i, Z.val i = q' i + centres (ν i)) ∧
        (∀ t, groundEnergy m (p t) < c - δ / 2) ∧
        (∀ t i j, i ≠ j → s / 2 ≤ dist ((p t).val i) ((p t).val j)) ∧
        ∀ (t : I) i, (p t).val i =
          AffineMap.lineMap (q i) (q' i) (t : ℝ) + centres (ν i) := by
  obtain ⟨ε₀, hε₀, hSegment⟩ := exists_uniform_groundEnergy_close_shape_segment m hs hδ
  let ε := min ε₀ (s / 4)
  refine ⟨ε, lt_min hε₀ (by positivity), ?_⟩
  intro A ν centres q q' Y c hY hSep hE hClose
  let z (i : Fin m.nuclei) := q' i + centres (ν i)
  have hz : dist Y.val z ≤ dist q q' := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [hY i, dist_eq_norm, show z i = q' i + centres (ν i) from rfl, add_sub_add_right_eq_sub, ← dist_eq_norm]
    exact dist_le_pi_dist q q' i
  have hzSmall : dist Y.val z < s / 4 := (hz.trans_lt hClose).trans_le (min_le_right _ _)
  have hInj : Function.Injective z := by
    intro i j he
    by_contra hij
    have h := pair_distance_le_add_nuclear_displacement Y.val z i j
    rw [he, dist_self, zero_add] at h
    linarith only [h, hSep i j hij, hzSmall, hs]
  let Z : Configuration m := ⟨z, hInj⟩
  have hZ (i : Fin m.nuclei) : Z.val i = q' i + centres (ν i) := rfl
  obtain ⟨p, hpE, hpSep, hpLine, _⟩ := hSegment Y Z c hSep hE
    ((hz.trans_lt hClose).trans_le (min_le_left _ _))
  refine ⟨Z, p, hZ, hpE, hpSep, ?_⟩
  intro t i
  simp only [hpLine, AffineMap.lineMap_apply_module', Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    hY, hZ, add_sub_add_right_eq_sub, add_assoc]

set_option maxHeartbeats 5500000 in
/-- On a distant shell, actual sixth-order rigid translation opens a
uniform margin even from the closed energy level. A small shape
correction then reaches the target offsets at the new centres. -/
theorem uniform_groundEnergy_shape_reopening_on_shell
    {A : Type*} [Fintype A] [Nontrivial A] [LinearOrder A]
    (m : Molecule) (ν : Fin m.nuclei → A) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hKne : K.Nonempty)
    {s : ℝ} (hs : 0 < s) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∃ δ > 0, ∃ ε > 0,
      ∀ r ∈ Icc T (2 * T), ∀ Q ∈ K, ∀ (Y : Configuration m) (centres : A → Spatial)
        (q' : Positions m.nuclei) (c : ℝ),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (centres a) (Q a)) →
      (∀ i j, i ≠ j → ν i = ν j → s ≤ dist (Y.val i) (Y.val j)) →
      (∀ a b, a ≠ b → r ≤ dist (centres a) (centres b)) →
      (∃ a b, a ≠ b ∧ dist (centres a) (centres b) = r) →
      groundEnergy m Y ≤ c →
      dist (fun i => Y.val i - centres (ν i)) q' < ε →
      ∃ (Z : Configuration m) (centres' : A → Spatial),
        (∀ i, Z.val i = q' i + centres' (ν i)) ∧
        (∀ a b, a ≠ b → T / 2 ≤ dist (centres' a) (centres' b)) ∧
        groundEnergy m Z < c - δ / 2 ∧
        JoinedIn {W | groundEnergy m W ≤ c} Y Z := by
  obtain ⟨R, κ, hR, hκ, hExit⟩ :=
    uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact m ν hν hn hK hKne
  let ρ : ℝ := 1 / 16
  have hρ : 0 < ρ := by norm_num [ρ]
  let T₀ := max R (8 * s)
  refine ⟨T₀, hR.trans (le_max_left _ _), ?_⟩
  intro T hT
  have hRT : R ≤ T := (le_max_left _ _).trans hT
  have hST : 8 * s ≤ T := (le_max_right _ _).trans hT
  have hTPos : 0 < T := zero_lt_one.trans_le (hR.trans hRT)
  let δ := κ * ρ ^ 2 / (2 * T) ^ (6 : ℕ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨ε, hε, hSegment⟩ := exists_uniform_groundEnergy_fixedCentres_shape_segment m hs hδ
  refine ⟨δ, hδ, ε, hε, ?_⟩
  intro r hr Q hQ Y centres q' c hShape hInternal hCentres hClosest hLevel hClose
  have hrPos : 0 < r := hTPos.trans_le hr.1
  obtain ⟨hSep, y, hy, hMargin, move, p, _, _, _, hp⟩ :=
    hExit r (hRT.trans hr.1) ρ hρ le_rfl Q hQ Y centres hShape hCentres hClosest
  let W := fragmentTranslatedConfiguration Y ν hSep y
  let centres' (a : A) := centres a + fragmentBlockDisplacement y a
  let q (i : Fin m.nuclei) := Y.val i - centres (ν i)
  have hyBall : y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right, hy]
    nlinarith only [mul_pos hρ hrPos]
  have hW (i : Fin m.nuclei) : W.val i = Y.val i + fragmentBlockDisplacement y (ν i) :=
    fragmentTranslatedConfiguration_apply Y ν hSep hyBall i
  have hWOffset (i : Fin m.nuclei) : W.val i = q i + centres' (ν i) := by
    rw [hW]
    dsimp only [centres', q]
    abel
  have hShift (i : Fin m.nuclei) : dist (W.val i) (Y.val i) ≤ ρ * r := by
    rw [hW, dist_eq_norm, add_sub_cancel_left, ← hy]
    exact norm_fragmentBlockDisplacement_le y (ν i)
  have hSepW (i j : Fin m.nuclei) (hij : i ≠ j) : s ≤ dist (W.val i) (W.val j) := by
    by_cases hLabel : ν i = ν j
    · rw [hW, hW, hLabel, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]
      exact hInternal i j hij hLabel
    · have hChange := dist_dist_dist_le (W.val i) (W.val j) (Y.val i) (Y.val j)
      have hDiff : |dist (W.val i) (W.val j) - dist (Y.val i) (Y.val j)| ≤ 2 * (ρ * r) := by
        rw [Real.dist_eq] at hChange
        exact hChange.trans
          (by linarith only [hShift i, hShift j] :
            dist (W.val i) (Y.val i) + dist (W.val j) (Y.val j) ≤ 2 * (ρ * r))
      have hLow := (abs_le.mp hDiff).1
      have hSepY := hSep i j hLabel
      norm_num [ρ] at hLow hSepY
      linarith only [hLow, hSepY, hST, hr.1]
  have hδr : δ ≤ κ * ρ ^ 2 / r ^ (6 : ℕ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hrPos.le hr.2 _)
  have hWE : groundEnergy m W ≤ c - δ := by
    change groundEnergy m W < groundEnergy m Y - κ * ρ ^ 2 / r ^ (6 : ℕ) at hMargin
    linarith only [hMargin, hδr, hLevel]
  obtain ⟨Z, p', hZ, hp', _, _⟩ := hSegment ν centres' q q' W c hWOffset hSepW hWE hClose
  refine ⟨Z, centres', hZ, ?_, ?_, ?_⟩
  · intro a b hab
    have hChange := dist_dist_shiftedFragmentCentres_le centres y a b
    change dist (dist (centres' a) (centres' b)) (dist (centres a) (centres b)) ≤ 2 * ‖y‖ at hChange
    rw [Real.dist_eq, hy] at hChange
    have hLow := (abs_le.mp hChange).1
    norm_num [ρ] at hLow
    linarith only [hLow, hCentres a b hab, hr.1, hrPos]
  · simpa only [p'.target] using hp' 1
  · have hJoin : JoinedIn {W | groundEnergy m W ≤ c} Y W := by
      refine ⟨p, ?_⟩
      intro t
      change groundEnergy m (p t) ≤ c
      rcases eq_or_lt_of_le t.property.1 with he | ht
      · have ht₀ : t = 0 := Subtype.ext he.symm
        simpa only [ht₀, p.source] using hLevel
      · exact (hp t ht).le.trans hLevel
    have hJoin' : JoinedIn {W | groundEnergy m W ≤ c} W Z := by
      exact ⟨p', fun t => (hp' t).le.trans (by linarith only [hδ])⟩
    exact hJoin.trans hJoin'

end Isomerization
