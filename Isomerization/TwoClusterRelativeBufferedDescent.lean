import Isomerization.TwoClusterRelativeDescent

open Filter Metric Set
open scoped unitInterval

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5800000 in
/-- The physical displacement exit in fixed two-fragment shapes gives an
inverse-sixth margin in the anchored relative-centre chart. The new
radius is at least half the original radius. -/
theorem exists_twoCluster_relative_buffered_descent
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (L : ℝ) (Y : Spatial → Configuration m)
    (hShape : ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a)) :
    ∃ R κ : ℝ, 1 ≤ R ∧ 0 < κ ∧ ∀ (D : ℝ) (x : Spatial), R ≤ ‖x‖ → groundEnergy m (Y x) < D →
      ∃ z : Spatial, ‖x‖ / 2 ≤ ‖z‖ ∧ JoinedIn {W | groundEnergy m W < D} (Y x) (Y z) ∧
        groundEnergy m (Y z) - D ≤ -(κ / ‖z‖ ^ (6 : ℕ)) := by
  obtain ⟨R₀, κ₀, hR₀, hκ₀, hExit⟩ :=
    uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact m ν hν hn
      (isCompact_singleton (x := Q)) (singleton_nonempty _)
  let R := max R₀ (2 * max L 0 + 1)
  let ρ : ℝ := 1 / 16
  let κ := κ₀ * ρ ^ 2 / (2 : ℝ) ^ (6 : ℕ)
  have hρ : 0 < ρ := by norm_num [ρ]
  refine ⟨R, κ, hR₀.trans (le_max_left _ _), by dsimp only [κ]; positivity, ?_⟩
  intro D x hx hxE
  let r := ‖x‖
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hx
  have hr : 0 < r := zero_lt_one.trans_le (hR₀.trans hr₀)
  have hOut : L < r / 2 := by
    have h := (le_max_right R₀ (2 * max L 0 + 1)).trans hx
    linarith only [h, le_max_left L 0]
  let c := twoClusterRelativeCentre x
  have hOrig := hShape x (hOut.trans_le (by linarith only [hr]))
  obtain ⟨hSep, y, hy, hDrop, displacement, configuration, _, _, _, hPathBelow⟩ :=
    hExit r hr₀ ρ hρ le_rfl Q (mem_singleton Q) (Y x) c hOrig
      (fun a b hab => (dist_twoClusterRelativeCentre x hab).ge)
      ⟨false, true, Bool.false_ne_true, dist_twoClusterRelativeCentre x Bool.false_ne_true⟩
  let W := fragmentTranslatedConfiguration (Y x) ν hSep y
  let c' (a : Bool) := c a + fragmentBlockDisplacement y a
  let z := c' true - c' false
  have hyBall : y ∈ ball (0 : FragmentDisplacements Bool) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right, hy]
    nlinarith only [mul_pos hρ hr]
  have hW (a : Bool) : nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (c' a) (Q a) :=
    nuclearFragmentConfiguration_fragmentTranslatedConfiguration (Y x) ν c Q hOrig hSep hyBall a
  have hNear : ‖z - x‖ ≤ 2 * (ρ * r) := by
    have hEq : z - x = fragmentBlockDisplacement y true - fragmentBlockDisplacement y false := by
      simp only [z, c', c, twoClusterRelativeCentre, Bool.false_eq_true, if_false, if_true, zero_add]
      abel
    rw [hEq, two_mul, ← hy]
    exact (norm_sub_le _ _).trans (add_le_add (norm_fragmentBlockDisplacement_le y true)
      (norm_fragmentBlockDisplacement_le y false))
  have hz : r / 2 ≤ ‖z‖ := by
    have hR : r ≤ ‖z‖ + ‖z - x‖ := by
      have h := norm_sub_le z (z - x)
      simpa only [sub_sub_cancel] using h
    norm_num [ρ] at hNear
    linarith only [hR, hNear, hr]
  have hEq := eq_translate_of_twoClusterRelativeLayout m ν Q W (Y z) c' rfl hW
    (hShape z (hOut.trans_le hz))
  have hEnergy : groundEnergy m W = groundEnergy m (Y z) := by rw [hEq, groundEnergy_translate]
  have hStrictZ : groundEnergy m (Y z) < D := by
    change groundEnergy m W < groundEnergy m (Y x) - κ₀ * ρ ^ 2 / r ^ (6 : ℕ) at hDrop
    rw [hEnergy] at hDrop
    linarith only [hDrop, hxE, show 0 < κ₀ * ρ ^ 2 / r ^ (6 : ℕ) by positivity]
  let translatePath : Path (Y z) W :=
    { toFun := fun t => translate m ((t : ℝ) • c' false) (Y z)
      continuous_toFun := continuous_translate (continuous_subtype_val.smul continuous_const) continuous_const
      source' := by apply Subtype.ext; funext i; simp [translate]
      target' := by
        change translate m ((1 : ℝ) • c' false) (Y z) = W
        simpa only [one_smul] using hEq.symm }
  have hAligned : JoinedIn {V | groundEnergy m V < D} (Y z) W :=
    ⟨translatePath, fun t => by
      change groundEnergy m (translate m ((t : ℝ) • c' false) (Y z)) < D
      rwa [groundEnergy_translate]⟩
  have hExitPath : JoinedIn {V | groundEnergy m V < D} (Y x) W := by
    refine ⟨configuration, fun t => ?_⟩
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · have ht₀ : t = 0 := Subtype.ext ht.symm
      simpa only [ht₀, configuration.source] using hxE
    · exact (hPathBelow t ht).trans hxE
  have hScale : κ / ‖z‖ ^ (6 : ℕ) ≤ κ₀ * ρ ^ 2 / r ^ (6 : ℕ) := by
    dsimp only [κ]
    rw [div_div, ← mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr _)
      (pow_le_pow_left₀ hr.le (by linarith only [hz]) _)
  refine ⟨z, hz, hExitPath.trans hAligned.symm, ?_⟩
  change groundEnergy m W < groundEnergy m (Y x) - κ₀ * ρ ^ 2 / r ^ (6 : ℕ) at hDrop
  rw [hEnergy] at hDrop
  linarith only [hDrop, hxE, hScale]

/-- Strict entries tending to infinity can be buffered in their original
strict sublevel components, and their new radii still tend to infinity. -/
theorem exists_twoCluster_relative_buffered_sequence
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (L : ℝ) (Y : Spatial → Configuration m)
    (hShape : ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a))
    (D : ℝ) (initial : ℕ → Spatial) (hFar : Tendsto (fun j => ‖initial j‖) atTop atTop)
    (hBelow : ∀ j, groundEnergy m (Y (initial j)) < D) :
    ∃ κ > 0, ∃ (k : ℕ) (entry : ℕ → Spatial),
      Tendsto (fun j => ‖entry j‖) atTop atTop ∧
      (∀ j, JoinedIn {W | groundEnergy m W < D} (Y (initial (k + j))) (Y (entry j))) ∧
      (∀ j, groundEnergy m (Y (entry j)) - D ≤ -(κ / ‖entry j‖ ^ (6 : ℕ))) := by
  obtain ⟨R, κ, _, hκ, hExit⟩ := exists_twoCluster_relative_buffered_descent m ν hν hn Q L Y hShape
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_atTop.1 hFar) R)
  choose entry hRadius hJoin hMargin using fun j =>
    hExit D (initial (k + j)) (hk _ (Nat.le_add_right k j)) (hBelow _)
  refine ⟨κ, hκ, k, entry, tendsto_atTop.2 fun B => ?_, hJoin, hMargin⟩
  have hShift : StrictMono (fun j : ℕ => k + j) := fun _ _ h => Nat.add_lt_add_left h k
  filter_upwards [(tendsto_atTop.1 (hFar.comp hShift.tendsto_atTop)) (2 * B)] with j hj
  change 2 * B ≤ ‖initial (k + j)‖ at hj
  linarith only [hj, hRadius j]

end Isomerization
