import Isomerization.GroundFragmentTranslationUnitSupports
import Isomerization.GroundFragmentTranslationExitGeometry
import Isomerization.GroundFragmentTranslationLineEntrance

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

/-- At sufficiently separated compact shapes, rigid translations give a
collision-free path that immediately drops below the entrance energy and
exits at distance `ρ*r` with a uniform inverse-sixth energy margin. -/
theorem uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ R κ : ℝ, 1 ≤ R ∧ 0 < κ ∧ ∀ r ≥ R, ∀ ρ > 0, ρ ≤ 1 / 16 → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) → (∃ a b, a ≠ b ∧ dist (c a) (c b) = r) →
      ∃ hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k),
      let layout := fragmentTranslatedConfiguration Y ν hSep
      ∃ y : FragmentDisplacements ι, ‖y‖ = ρ * r ∧
        groundEnergy m (layout y) < groundEnergy m Y - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
        ∃ (displacement : Path (0 : FragmentDisplacements ι) y)
          (configuration : Path Y (layout y)),
          (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
          (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
          (∀ (t : unitInterval) (j : Fin m.nuclei),
            (configuration t).val j = Y.val j + fragmentBlockDisplacement (displacement t) (ν j)) ∧
          ∀ t : unitInterval, 0 < (t : ℝ) → groundEnergy m (configuration t) < groundEnergy m Y := by
  obtain ⟨R₁, γ, hR₁, hγ, hUnits⟩ := uniform_ground_fragmentTranslation_unit_supports_on_compact m ν hn hK hne
  obtain ⟨R₂, hR₂, hGeometry⟩ := exists_uniform_groundFragmentTranslationExitGeometry_on_compact m ν hK
  let κ := γ / 1024
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨max (2 * R₁) R₂, κ, hR₂.trans (le_max_right _ _), hκ, ?_⟩
  intro r hr ρ hρ hρmax Q hQ Y c hShape hCentres hClosest
  have hr₁ : 2 * R₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂ : R₂ ≤ r := (le_max_right _ _).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR₂.trans hr₂)
  obtain ⟨hSep, hLocal⟩ := hGeometry r hr₂ ρ hρ hρmax Q hQ Y c hShape hCentres hClosest
  refine ⟨hSep, exists_groundEnergy_sixthOrder_translation_from_entrance_of_upper_line Y ν hr₀ hρ hκ hSep ?_⟩
  intro y hy
  let Z := fragmentTranslatedConfiguration Y ν hSep y
  let c' (a : ι) := c a + fragmentBlockDisplacement y a
  obtain ⟨hZShape, r', hr', hLower, hUpper, hCentres', ⟨a, b, hab, hClosest'⟩, _hCore, hSep', hRebase⟩ :=
    hLocal y hy
  have hr₁' : R₁ ≤ r' := (show R₁ ≤ r / 2 by linarith only [hr₁]).trans hLower
  obtain ⟨v, g, hv, hDiff, hContact, hCurvature, hLine⟩ :=
    hUnits r' hr₁' Q hQ Z c' hZShape hCentres' hab hClosest' (hν a) (hν b)
  have hCmp : 2 * (κ / r ^ (8 : ℕ)) < γ / (r') ^ (8 : ℕ) := by
    calc
      _ = (γ / 2) / (2 * r) ^ (8 : ℕ) := by dsimp [κ]; ring
      _ < γ / (2 * r) ^ (8 : ℕ) :=
        div_lt_div_of_pos_right (by linarith only [hγ]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hγ.le (by positivity) (pow_le_pow_left₀ hr'.le hUpper _)
  refine ⟨v, g, hv, hDiff, hContact, ?_, ?_⟩
  · have hContinuous : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have hTime : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (hContinuous.continuousAt (x := (0 : ℝ))).tendsto
    have hBall : ball (0 : FragmentDisplacements ι) (2 * ρ * r') ∈ 𝓝 0 :=
      ball_mem_nhds (0 : FragmentDisplacements ι) (by positivity)
    filter_upwards [hTime.eventually hRebase, hTime.eventually hBall, hLine]
      with t hMove ht hTrial
    obtain ⟨W, hEnergy, hW⟩ := hTrial
    have hEq : W = fragmentTranslatedConfiguration Z ν hSep' (t • v) := by
      apply Subtype.ext
      funext i
      rw [hW i, fragmentTranslatedConfiguration_apply Z ν hSep' ht i]
    change groundEnergy m (fragmentTranslatedConfiguration Y ν hSep (y + t • v)) ≤ g t
    rw [← hMove, ← hEq]
    exact hEnergy
  · rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hCurvature
    exact hCurvature.trans_lt (neg_lt_neg hCmp)

end Isomerization
