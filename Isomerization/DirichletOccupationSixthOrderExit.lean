import Isomerization.DirichletOccupationUnitSupports
import Isomerization.FragmentTranslationDirichletSectorContinuity
import Isomerization.GroundFragmentTranslationDirichletLineEntrance
import Isomerization.GroundFragmentTranslationExitGeometry

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

/-- Rigid movement of sufficiently separated near-optimal fixed
occupations yields a collision-free sixth-order exit below the
fixed-sector entrance energy. The physical ball radius stays fixed
as its centres move with the nuclei. -/
theorem uniform_nearOptimal_dirichletOccupation_sixthOrder_exit_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ δ R R₀ ρ₀ κ : ℝ, 0 < δ ∧ 1 ≤ R ∧ 0 < R₀ ∧ 0 < ρ₀ ∧ 0 < κ ∧
      ∀ r ≥ R, ∀ ρ > 0, ρ ≤ ρ₀ → ∀ s ≥ R₀, s ≤ r / 16 → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) → (∃ a b, a ≠ b ∧ dist (c a) (c b) = r) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∃ hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k),
      let layout := fragmentTranslatedConfiguration Y ν hSep
      let E (y : FragmentDisplacements ι) :=
        closedDirichletGroundEnergy m (layout y) (clusterOccupationSector s (c + fragmentBlockDisplacement y) q)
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
  obtain ⟨δ, S, R₀, γ, hδ, hS, hR₀, hγ, hUnits⟩ :=
    uniform_nearOptimal_dirichlet_occupation_unit_supports_on_compact m ν hn hK hne
  obtain ⟨R₂, hR₂, hGeometry⟩ := exists_uniform_groundFragmentTranslationExitGeometry_on_compact m ν hK
  obtain ⟨H, _hH, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  obtain ⟨C, hC, hLipschitz⟩ := exists_closedDirichletOccupation_groundEnergy_lipschitz (ι := ι)
  let N := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let ρ₀ := min (1 / 16 : ℝ) (1 / (4 * C * (N + 1)))
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  let κ := γ / 1024
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let R := max (2 * S) (max R₂ (8 * H))
  have hR₂' : R₂ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨δ, R, R₀, ρ₀, κ, hδ, hR₂.trans hR₂', hR₀, hρ₀, hκ, ?_⟩
  intro r hr ρ hρ hρmax s hs hsSize Q hQ Y c hShape hCentres hClosest q hNear
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR₂.trans (hR₂'.trans hr))
  have hrS : 2 * S ≤ r := (le_max_left _ _ : 2 * S ≤ R).trans hr
  have hρsmall : ρ ≤ 1 / 16 := hρmax.trans (min_le_left _ _)
  have hρscale : 2 * ρ * r ≤ r / 8 := by
    linarith only [mul_le_mul_of_nonneg_right hρsmall hr₀.le]
  have hsCore : s < r / 8 := by linarith only [hsSize, hr₀]
  have hCore (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
    have hJ := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hNuc Q hQ) hShape j)
    have hHr : 8 * H ≤ r := ((le_max_right _ _).trans (le_max_right _ _ : max R₂ _ ≤ R)).trans hr
    linarith only [hJ, hHr]
  obtain ⟨a₀, b₀, hab₀, hDist₀⟩ := hClosest
  have hActive := (hUnits Q hQ Y c hShape r (by linarith only [hrS, hS]) hCentres s hs hsCore q hNear
    hab₀ hDist₀ (hν a₀) (hν b₀)).1
  obtain ⟨hSep, hLocal⟩ := hGeometry r (hR₂'.trans hr) ρ hρ hρsmall Q hQ Y c hShape hCentres
    ⟨a₀, b₀, hab₀, hDist₀⟩
  let layout := fragmentTranslatedConfiguration Y ν hSep
  let E (y : FragmentDisplacements ι) :=
    closedDirichletGroundEnergy m (layout y) (clusterOccupationSector s (c + fragmentBlockDisplacement y) q)
  let A := ball (0 : FragmentDisplacements ι) (2 * ρ * r)
  have hSumNorm (y : FragmentDisplacements ι) : (∑ j, ‖fragmentBlockDisplacement y j‖) ≤ N * ‖y‖ := by
    calc
      _ ≤ ∑ _j : ι, ‖y‖ := Finset.sum_le_sum (fun j _ => norm_fragmentBlockDisplacement_le y j)
      _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSmall (y : FragmentDisplacements ι) (hy : y ∈ A) :
      (∑ j, ‖fragmentBlockDisplacement y j‖) ≤ r / (2 * C) := by
    have hNorm : ‖y‖ < 2 * ρ * r := by simpa only [A, mem_ball, dist_zero_right] using hy
    have hρC : ρ ≤ 1 / (4 * C * (N + 1)) := hρmax.trans (min_le_right _ _)
    have hScale : ρ * (4 * C * (N + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hρC
    calc
      _ ≤ N * (2 * ρ * r) := (hSumNorm y).trans (mul_le_mul_of_nonneg_left hNorm.le hN)
      _ ≤ (N + 1) * (2 * ρ * r) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by
        convert mul_le_mul_of_nonneg_right hScale hr₀.le using 1 <;> ring)
  let B := max 0 (dirichletOccupationCoulombLipschitzConstant m)
  have hB : 0 ≤ B := le_max_left _ _
  have hELip : LipschitzOnWith (Real.toNNReal (B * N / r ^ 2)) E A := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hBound := hLipschitz r hr₀ s hsCore c (fragmentBlockDisplacement y) (fragmentBlockDisplacement z)
      (hSmall y hy) (hSmall z hz) hCentres m Y ν hCore q hActive (layout y) (layout z)
      (fragmentTranslatedConfiguration_apply Y ν hSep hy) (fragmentTranslatedConfiguration_apply Y ν hSep hz)
    have hBlock (j : ι) : fragmentBlockDisplacement y j - fragmentBlockDisplacement z j =
        fragmentBlockDisplacement (y - z) j := by ext i; rfl
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ B * N / r ^ 2), dist_eq_norm]
    calc
      _ ≤ dirichletOccupationCoulombLipschitzConstant m *
            (∑ j, ‖fragmentBlockDisplacement y j - fragmentBlockDisplacement z j‖) / r ^ 2 := hBound
      _ ≤ B * (∑ j, ‖fragmentBlockDisplacement (y - z) j‖) / r ^ 2 := by
        simp only [hBlock]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun j _ => norm_nonneg _))
          (by positivity)
      _ ≤ B * (N * ‖y - z‖) / r ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hSumNorm (y - z)) hB) (by positivity)
      _ = _ := by ring
  refine ⟨hSep, exists_closedDirichletGroundEnergy_sixthOrder_translation_from_entrance_of_upper_line
    m Y ν s c q hr₀ hρ hκ hSep hELip.continuousOn ?_⟩
  intro y hy
  let Z := layout y
  let c' := c + fragmentBlockDisplacement y
  obtain ⟨hZShape, r', hr', hLower, hUpper, hCentres', ⟨a,b,hab,hClosest'⟩, _hCore', hSep', hRebase⟩ :=
    hLocal y hy
  have hrS' : S ≤ r' := (show S ≤ r / 2 by linarith only [hrS]).trans hLower
  have hs' : s < r' / 8 := by
    have hyNorm : ‖y‖ < 2 * ρ * r := by simpa only [mem_ball, dist_zero_right] using hy
    have hRate := dist_dist_shiftedFragmentCentres_le c y a b
    have hDistVal : dist (c a + fragmentBlockDisplacement y a) (c b + fragmentBlockDisplacement y b) = r' :=
      hClosest'
    rw [Real.dist_eq, hDistVal] at hRate
    linarith only [hsSize, hyNorm, hρscale, (abs_le.mp hRate).1, hCentres a b hab, hr₀]
  obtain ⟨_, v, g, hv, hDiff, hContact, hCurvature, hLine⟩ :=
    hUnits Q hQ Z c' hZShape r' hrS' hCentres' s hs hs' q hNear hab hClosest' (hν a) (hν b)
  have hCmp : 2 * (κ / r ^ (8 : ℕ)) < γ / r' ^ (8 : ℕ) := by
    calc
      _ = (γ / 2) / (2 * r) ^ (8 : ℕ) := by dsimp [κ]; ring
      _ < γ / (2 * r) ^ (8 : ℕ) := div_lt_div_of_pos_right (by linarith only [hγ]) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hγ.le (by positivity) (pow_le_pow_left₀ hr'.le hUpper _)
  refine ⟨v, g, hv, hDiff, hContact, ?_, hCurvature.trans_lt (neg_lt_neg hCmp)⟩
  have hCont : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hTime : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (hCont.continuousAt (x := (0 : ℝ))).tendsto
  have hBall : ball (0 : FragmentDisplacements ι) (2 * ρ * r') ∈ 𝓝 0 :=
    ball_mem_nhds (0 : FragmentDisplacements ι) (by positivity)
  filter_upwards [hTime.eventually hRebase, hTime.eventually hBall, hLine] with t hMove ht hTrial
  obtain ⟨W, hW, hEn⟩ := hTrial
  have hEq : W = fragmentTranslatedConfiguration Z ν hSep' (t • v) := by
    apply Subtype.ext
    funext i
    rw [hW i, fragmentTranslatedConfiguration_apply Z ν hSep' ht i]
  have hCompose : c + fragmentBlockDisplacement (y + t • v) =
      c' + fragmentBlockDisplacement (t • v) := by
    funext j
    have hBlock : fragmentBlockDisplacement (y + t • v) j =
        fragmentBlockDisplacement y j + fragmentBlockDisplacement (t • v) j := by ext k; rfl
    simp only [c', Pi.add_apply, hBlock, add_assoc]
  change closedDirichletGroundEnergy m (layout (y + t • v))
    (clusterOccupationSector s (c + fragmentBlockDisplacement (y + t • v)) q) ≤ g t
  rw [show layout (y + t • v) = fragmentTranslatedConfiguration Z ν hSep' (t • v) from hMove.symm,
    ← hEq, hCompose]
  exact hEn

end Isomerization
