import Isomerization.ClosePairLocalizedTrial
import Isomerization.ClusterOccupationSelection
import Isomerization.ClusterOccupationUpper
import Isomerization.DirichletOccupationSixthOrderExit

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

/-- A sixth-order exit of a near-optimal fine occupation at a
power-separated triple supplies a supported neutral pair trial at
its rigid endpoint. The spectator removal preserves a uniform
sixth-order margin. -/
theorem uniform_exists_supported_neutral_closePair_trial_of_dirichlet_exit_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (hPairPos : 0 < (nuclearSubset m ν {i, j}).electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ δ R s ρ α : ℝ, 0 < δ ∧ 1 ≤ R ∧ 0 < s ∧ 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < α ∧
      ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      dist (c i) (c j) = r → η₀ * r ^ 24 ≤ dist (c i) (c k) →
      ∀ q : ElectronAllocation ι m.electrons,
      q.val i + q.val j = (nuclearSubset m ν {i, j}).electrons →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ≤
        clusterOccupationThreshold m Y ν q →
      ∃ hSep : ∀ a b, ν a ≠ ν b → 2 * (2 * ρ * r) ≤ dist (Y.val a) (Y.val b),
      ∃ y : FragmentDisplacements ι, ‖y‖ = ρ * r ∧
        let layout := fragmentTranslatedConfiguration Y ν hSep
        let Y' := layout y
        let c' := c + fragmentBlockDisplacement y
        let d := dist (c' i) (c' j)
        (∀ a b, a ≠ b → r / 2 ≤ dist (c' a) (c' b)) ∧
        d ≤ 2 * r ∧ (η₀ / (2 ^ 25 : ℝ)) * d ^ 24 ≤ dist (c' i) (c' k) ∧
        (∀ a, nuclearFragmentConfiguration m Y' ν a = translate (nuclearFragment m ν a) (c' a) (Q a)) ∧
        closedDirichletGroundEnergy m Y' (clusterOccupationSector s c' q) <
          clusterOccupationThreshold m Y' ν q - α / d ^ 6 ∧
        (∃ (displacement : Path (0 : FragmentDisplacements ι) y) (configuration : Path Y Y'),
          (∀ t : unitInterval, ‖displacement t‖ ≤ ρ * r) ∧
          (∀ t : unitInterval, configuration t = layout (displacement t)) ∧
          (∀ (t : unitInterval) (a : Fin m.nuclei),
            (configuration t).val a = Y.val a + fragmentBlockDisplacement (displacement t) (ν a)) ∧
          ∀ t : unitInterval, 0 < (t : ℝ) →
            closedDirichletGroundEnergy m (configuration t)
                (clusterOccupationSector s (c + fragmentBlockDisplacement (displacement t)) q) <
              closedDirichletGroundEnergy m Y (clusterOccupationSector s c q)) ∧
        ∃ ψ : Spinor (q.val i + q.val j), testState ψ ∧
          (∀ z x, ψ z x ≠ 0 → ∀ a, dist (x a) (c' i) < d / 8 ∨ dist (x a) (c' j) < d / 8) ∧
          fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y' ν {i, j})
              (q.val i + q.val j) ψ <
            fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y' ν i) (q.val i) +
              fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y' ν j) (q.val j) -
              (α / 4) / d ^ 6 := by
  obtain ⟨δ, R₀, s₀, ρ₀, κ, hδ, hR₀, hs₀, hρ₀, hκ, hExit⟩ :=
    uniform_nearOptimal_dirichletOccupation_sixthOrder_exit_on_compact m ν hν hn hK hne
  obtain ⟨B₁, D₁, _, _, hUpper⟩ :=
    closedDirichletGroundEnergy_le_clusterOccupation_on_compact m ν m.electrons hK zero_lt_one
  obtain ⟨B, _, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let ρ := min ρ₀ (1 / 4)
  let s := max s₀ (B₁ + 1)
  let α := κ * ρ ^ 2 / 64
  let η := η₀ / (2 ^ 25 : ℝ)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρquarter : ρ ≤ 1 / 4 := min_le_right _ _
  have hs : 0 < s := hs₀.trans_le (le_max_left _ _)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨L₀, hL₀, hPair⟩ :=
    uniform_exists_supported_neutral_closePair_trial_of_dirichlet_margin
      m ν hij hik hjk hCover hPairPos hK hne hη hα
  let L := max L₀ (max (2 * B₁ + D₁) (max (max s B) (16 / η)))
  let R := max R₀ (max (1 / η₀) (max (16 * s) (2 * L)))
  have hR₀R : R₀ ≤ R := le_max_left _ _
  refine ⟨δ, R, s, ρ, α, hδ, hR₀.trans hR₀R, hs, hρ, hρquarter, hα, ?_⟩
  intro r hr Q hQ Y c hShape hCentres hNear hFar q hCount hOpt hEntrance
  have hr₁ := (hR₀.trans hR₀R).trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hrη : 1 / η₀ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrS : 16 * s ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  have hrL : 2 * L ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
  obtain ⟨hSep, y, hy, hDrop, hPath⟩ := hExit r (hR₀R.trans hr) ρ hρ (min_le_left _ _)
    s (le_max_left _ _) (by linarith only [hrS]) Q hQ Y c hShape hCentres ⟨i, j, hij, hNear⟩ q hOpt
  let Y' := fragmentTranslatedConfiguration Y ν hSep y
  let c' := c + fragmentBlockDisplacement y
  let d := dist (c' i) (c' j)
  let D := dist (c' i) (c' k)
  have hySmall : ‖y‖ ≤ r / 4 := by
    rw [hy]
    linarith only [mul_le_mul_of_nonneg_right hρquarter hr₀.le]
  have hyBall : y ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right, hy]
    linarith only [mul_pos hρ hr₀]
  have hShape' (a : ι) : nuclearFragmentConfiguration m Y' ν a =
      translate (nuclearFragment m ν a) (c' a) (Q a) :=
    nuclearFragmentConfiguration_fragmentTranslatedConfiguration Y ν c Q hShape hSep hyBall a
  have hCentres' (a b : ι) (hab : a ≠ b) : r / 2 ≤ dist (c' a) (c' b) := by
    have hDist := dist_dist_shiftedFragmentCentres_le c y a b
    rw [Real.dist_eq] at hDist
    change r / 2 ≤ dist (c a + fragmentBlockDisplacement y a) (c b + fragmentBlockDisplacement y b)
    linarith only [(abs_le.mp hDist).1, hCentres a b hab, hySmall]
  obtain ⟨hdLower, hdUpper, hScale⟩ :=
    closePairSpectator_scales_of_small_shift c i j k y hr₁ hη₀ hrη hNear hFar hySmall
  have hdL : L ≤ d := (by linarith only [hrL] : L ≤ r / 2).trans hdLower
  have hd₀ : L₀ ≤ d := (le_max_left _ _).trans hdL
  have hPairDistance : 2 * B₁ + D₁ ≤ r / 2 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (by linarith only [hrL] : L ≤ r / 2))
  have hSUpper : B₁ < s := (lt_add_of_pos_right B₁ zero_lt_one).trans_le (le_max_right _ _)
  have hActive := (hUpper Q hQ Y' c' hShape'
    (fun a b hab => hPairDistance.trans (hCentres' a b hab)) s hSUpper q).1
  have hCore (a : Fin m.nuclei) : dist (Y'.val a) (c' (ν a)) ≤ B :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y' c' (hNuc Q hQ) hShape' a)
  have hM : max s B ≤ d := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hdL))
  have hdη : 16 / η ≤ d := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hdL))
  have hEtaD : 16 ≤ η * d := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hdη
  have hExtent : d + max s B ≤ D / 8 := by
    have hD : 16 * d ≤ D := calc
      _ ≤ (η * d) * d := mul_le_mul_of_nonneg_right hEtaD dist_nonneg
      _ = η * d ^ 2 := by ring
      _ ≤ η * d ^ 24 := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hL₀.trans hd₀) (by decide)) hη.le
      _ ≤ D := hScale
    linarith only [hM, hD]
  have hThreshold : clusterOccupationThreshold m Y ν q = clusterOccupationThreshold m Y' ν q := by
    rw [clusterOccupationThreshold_translate m Y ν Q c hShape q,
      clusterOccupationThreshold_translate m Y' ν Q c' hShape' q]
  have hMargin : closedDirichletGroundEnergy m Y' (clusterOccupationSector s c' q) <
      clusterOccupationThreshold m Y' ν q - α / d ^ 6 :=
    energy_lt_threshold_sub_inverseSixth_of_exit hr₀ (mul_pos hκ (pow_pos hρ _)) hdLower
      (hEntrance.trans_eq hThreshold) hDrop
  obtain ⟨ψ, hTest, hSupport, hEnergy⟩ :=
    hPair d hd₀ Q hQ Y' c' hShape' rfl D rfl hScale s B hCore hExtent q hCount hActive hMargin
  exact ⟨hSep, y, hy, hCentres', hdUpper, hScale, hShape', hMargin, hPath, ψ, hTest, hSupport, hEnergy⟩

end Isomerization
