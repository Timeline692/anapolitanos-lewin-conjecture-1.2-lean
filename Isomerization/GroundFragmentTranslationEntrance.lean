import Isomerization.GroundFragmentTranslationExit
import Isomerization.TranslationEntranceExit

open Filter Set Metric
open scoped Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A] {m : Molecule}

/-- Pointwise upper supports with quantitatively negative directional
curvature give a real collision-free fragment-translation path. The path
leaves its original ground energy immediately and ends on the target
displacement sphere with the sixth-order energy margin. -/
theorem exists_groundEnergy_sixthOrder_translation_from_entrance
    (Y : Configuration m) (ν : Fin m.nuclei → A)
    {r ρ κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hMargin : 2 * κ < γ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k)) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E := groundEnergy m ∘ layout
    (∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      ∃ g : FragmentDisplacements A → ℝ, ∃ u : FragmentDisplacements A,
        ContDiffAt ℝ 2 g y ∧ g y = E y ∧ (∀ᶠ x in 𝓝 y, E x ≤ g x) ∧
        ‖u‖ = 1 ∧ fderiv ℝ (fderiv ℝ g) y u u ≤ -(γ / r ^ (8 : ℕ))) →
    ∃ y : FragmentDisplacements A, ‖y‖ = ρ * r ∧
      groundEnergy m (layout y) < groundEnergy m Y - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      ∃ (displacement : Path (0 : FragmentDisplacements A) y)
        (configuration : Path Y (layout y)),
        (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
        (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
        (∀ (t : unitInterval) (j : Fin m.nuclei),
          (configuration t).val j = Y.val j + fragmentBlockDisplacement (displacement t) (ν j)) ∧
        ∀ t : unitInterval, 0 < (t : ℝ) → groundEnergy m (configuration t) < groundEnergy m Y := by
  intro layout E hSupport
  have hLayout : ContinuousOn layout (ball 0 (2 * ρ * r)) :=
    continuousOn_fragmentTranslatedConfiguration Y ν hSep
  have hZero : layout 0 = Y := fragmentTranslatedConfiguration_zero Y ν hSep
  have hE : ContinuousOn E (ball 0 (2 * ρ * r)) :=
    (groundEnergy_continuous m).comp_continuousOn hLayout
  have hEZero : E 0 = groundEnergy m Y := congrArg (groundEnergy m) hZero
  have hRadius : 0 < ρ * r := mul_pos hρ hr
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hRadius]
  have hPenalty : 0 < κ / r ^ (8 : ℕ) := div_pos hκ (pow_pos hr _)
  have hScaledMargin : 2 * (κ / r ^ (8 : ℕ)) < γ / r ^ (8 : ℕ) := by
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right hMargin (pow_pos hr _)
  obtain ⟨y, hy, hExit, displacement, hNorm, hDescent⟩ :=
    exists_path_from_entrance_of_upper_direction hRadius hInside hPenalty hScaledMargin hE hSupport
  have hBall (t : unitInterval) : displacement t ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right]
    exact (hNorm t).trans_lt hInside
  have hRange : range displacement ⊆ ball (0 : FragmentDisplacements A) (2 * ρ * r) := by
    rintro _ ⟨t, rfl⟩
    exact hBall t
  let configuration : Path Y (layout y) :=
    (displacement.map' (hLayout.mono hRange)).cast hZero.symm rfl
  have hConfig (t : unitInterval) : configuration t = layout (displacement t) := rfl
  have hScale : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  refine ⟨y, hy, ?_, displacement, configuration, hNorm, hConfig, ?_, ?_⟩
  · rw [hEZero, hScale] at hExit
    exact hExit
  · intro t j
    rw [hConfig t]
    exact fragmentTranslatedConfiguration_apply Y ν hSep (hBall t) j
  · intro t ht
    rw [hConfig t]
    exact (hDescent t ht).trans_eq hEZero

end Isomerization
