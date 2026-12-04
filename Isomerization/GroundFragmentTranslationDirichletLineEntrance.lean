import Isomerization.ClusterOccupationGeometry
import Isomerization.ClusterDirichletDomain
import Isomerization.GroundFragmentTranslationLineEntrance

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section
namespace Isomerization

/-- Contacting upper lines of the moving fixed-allocation Dirichlet
energy produce a collision-free departure from its initial level and
a quantitative sixth-order decrease at the translation radius. -/
theorem exists_closedDirichletGroundEnergy_sixthOrder_translation_from_entrance_of_upper_line
    {ι : Type*} [Fintype ι] (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (s : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι m.electrons)
    {r ρ κ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k)) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E (y : FragmentDisplacements ι) :=
      closedDirichletGroundEnergy m (layout y) (clusterOccupationSector s (c + fragmentBlockDisplacement y) q)
    ContinuousOn E (ball 0 (2 * ρ * r)) →
    (∀ y ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * r),
      ∃ v : FragmentDisplacements ι, ∃ g : ℝ → ℝ, ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
        g 0 = E y ∧ (∀ᶠ t in 𝓝 (0 : ℝ), E (y + t • v) ≤ g t) ∧
          iteratedDeriv 2 g 0 < -(2 * (κ / r ^ (8 : ℕ)))) →
    ∃ y : FragmentDisplacements ι, ‖y‖ = ρ * r ∧
      E y < closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      ∃ (displacement : Path (0 : FragmentDisplacements ι) y) (configuration : Path Y (layout y)),
        (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
        (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
        (∀ (t : unitInterval) (j : Fin m.nuclei),
          (configuration t).val j = Y.val j + fragmentBlockDisplacement (displacement t) (ν j)) ∧
        ∀ t : unitInterval, 0 < (t : ℝ) →
          closedDirichletGroundEnergy m (configuration t)
              (clusterOccupationSector s (c + fragmentBlockDisplacement (displacement t)) q) <
            closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) := by
  intro layout E hE hSupport
  have hLayout : ContinuousOn layout (ball 0 (2 * ρ * r)) :=
    continuousOn_fragmentTranslatedConfiguration Y ν hSep
  have hZero : layout 0 = Y := fragmentTranslatedConfiguration_zero Y ν hSep
  have hCentresZero : fragmentBlockDisplacement (0 : FragmentDisplacements ι) = 0 := by
    funext j
    ext k
    rfl
  have hEZero : E 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) := by
    dsimp only [E]
    rw [hZero, hCentresZero, add_zero]
  have hRadius : 0 < ρ * r := mul_pos hρ hr
  have hInside : ρ * r < 2 * ρ * r := by linarith only [hRadius]
  obtain ⟨y, hy, hExit, displacement, hNorm, hDescent⟩ :=
    exists_path_from_entrance_of_upper_line hRadius hInside (div_pos hκ (pow_pos hr 8)) hE
      (fun z hz => by
        obtain ⟨v, g, hv, hg, hContact, hAbove, hCurv⟩ := hSupport z hz
        exact ⟨v, g, hv, hg, hContact, hAbove,
          by simpa only [iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hCurv⟩)
  have hBall (t : unitInterval) : displacement t ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right]
    exact (hNorm t).trans_lt hInside
  have hRange : range displacement ⊆ ball (0 : FragmentDisplacements ι) (2 * ρ * r) := by
    rintro _ ⟨t, rfl⟩
    exact hBall t
  let configuration : Path Y (layout y) :=
    (displacement.map' (hLayout.mono hRange)).cast hZero.symm rfl
  have hConfig (t : unitInterval) : configuration t = layout (displacement t) := rfl
  have hScale : (κ / r ^ (8 : ℕ)) * (ρ * r) ^ 2 = κ * ρ ^ 2 / r ^ (6 : ℕ) := by
    field_simp
  refine ⟨y, hy, ?_, displacement, configuration, hNorm, hConfig, ?_, ?_⟩
  · rwa [hEZero, hScale] at hExit
  · intro t j
    rw [hConfig t]
    exact fragmentTranslatedConfiguration_apply Y ν hSep (hBall t) j
  · intro t ht
    rw [hConfig t]
    exact (hDescent t ht).trans_eq hEZero

end Isomerization
