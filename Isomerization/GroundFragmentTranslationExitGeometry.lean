import Isomerization.GroundFragmentTranslationExit
import Isomerization.DissociationUpper

open Filter Set Metric
open scoped Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A] {m : Molecule}

private theorem fragmentBlockDisplacement_add_for_exit (y w : FragmentDisplacements A) (a : A) :
    fragmentBlockDisplacement (y + w) a = fragmentBlockDisplacement y a + fragmentBlockDisplacement w a := by
  ext k
  rfl

/-- Moving the centres by the corresponding blocks of a translation changes
each two-centre distance by at most twice the total Euclidean displacement. -/
theorem dist_dist_shiftedFragmentCentres_le (c : A → Spatial) (y : FragmentDisplacements A) (a b : A) :
    dist (dist (c a + fragmentBlockDisplacement y a) (c b + fragmentBlockDisplacement y b))
      (dist (c a) (c b)) ≤ 2 * ‖y‖ := by
  have h := dist_dist_dist_le (c a + fragmentBlockDisplacement y a) (c b + fragmentBlockDisplacement y b) (c a) (c b)
  have hEq (k : A) : dist (c k + fragmentBlockDisplacement y k) (c k) = ‖fragmentBlockDisplacement y k‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  rw [hEq, hEq] at h
  exact h.trans ((add_le_add (norm_fragmentBlockDisplacement_le y a)
    (norm_fragmentBlockDisplacement_le y b)).trans_eq (two_mul _).symm)

/-- The same internal configurations describe the translated molecule
when their centres are shifted by the corresponding displacement. -/
theorem nuclearFragmentConfiguration_fragmentTranslatedConfiguration
    (Y : Configuration m) (ν : Fin m.nuclei → A) (c : A → Spatial)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a))
    {R : ℝ} (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R) (a : A) :
    nuclearFragmentConfiguration m (fragmentTranslatedConfiguration Y ν hSep y) ν a =
      translate (nuclearFragment m ν a) (c a + fragmentBlockDisplacement y a) (Q a) := by
  apply Subtype.ext
  funext j
  rw [nuclearFragmentConfiguration_apply, fragmentTranslatedConfiguration_apply Y ν hSep hy,
    nuclearFragmentEmbedding_label m ν a j, ← nuclearFragmentConfiguration_apply m Y ν a j, hY a]
  change (Q a).val j + c a + fragmentBlockDisplacement y a =
    (Q a).val j + (c a + fragmentBlockDisplacement y a)
  exact add_assoc _ _ _

/-- The two nested rigid translations agree with the rigid translation by
the vector sum as long as all their chart arguments lie in the open balls. -/
theorem fragmentTranslatedConfiguration_rebase
    (Y : Configuration m) (ν : Fin m.nuclei → A) {R R' : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R)
    (hSep' : ∀ j k, ν j ≠ ν k → 2 * R' ≤
      dist ((fragmentTranslatedConfiguration Y ν hSep y).val j) ((fragmentTranslatedConfiguration Y ν hSep y).val k))
    {w : FragmentDisplacements A} (hw : w ∈ ball 0 R') (hyw : y + w ∈ ball 0 R) :
    fragmentTranslatedConfiguration (fragmentTranslatedConfiguration Y ν hSep y) ν hSep' w =
      fragmentTranslatedConfiguration Y ν hSep (y + w) := by
  apply Subtype.ext
  funext j
  rw [fragmentTranslatedConfiguration_apply _ ν hSep' hw j,
    fragmentTranslatedConfiguration_apply Y ν hSep hy j,
    fragmentTranslatedConfiguration_apply Y ν hSep hyw j, fragmentBlockDisplacement_add_for_exit]
  exact add_assoc _ _ _

/-- Near the origin of the rebased chart the composition agrees as an actual
nuclear configuration on an ambient neighbourhood of the full displacement space. -/
theorem eventually_fragmentTranslatedConfiguration_rebase
    (Y : Configuration m) (ν : Fin m.nuclei → A) {R R' : ℝ} (hR' : 0 < R')
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R)
    (hSep' : ∀ j k, ν j ≠ ν k → 2 * R' ≤
      dist ((fragmentTranslatedConfiguration Y ν hSep y).val j) ((fragmentTranslatedConfiguration Y ν hSep y).val k)) :
    ∀ᶠ w in 𝓝 (0 : FragmentDisplacements A),
      fragmentTranslatedConfiguration (fragmentTranslatedConfiguration Y ν hSep y) ν hSep' w =
        fragmentTranslatedConfiguration Y ν hSep (y + w) := by
  have hw : ∀ᶠ w in 𝓝 (0 : FragmentDisplacements A), w ∈ ball 0 R' := ball_mem_nhds _ hR'
  have hT : Tendsto (fun w : FragmentDisplacements A => y + w) (𝓝 0) (𝓝 y) := by
    have h : Continuous (fun w : FragmentDisplacements A => y + w) := continuous_const.add continuous_id
    have h0 : ContinuousAt (fun w : FragmentDisplacements A => y + w) 0 := h.continuousAt
    simpa only [ContinuousAt, add_zero] using h0
  have hyw : ∀ᶠ w in 𝓝 (0 : FragmentDisplacements A), y + w ∈ ball 0 R :=
    hT.eventually (isOpen_ball.mem_nhds hy)
  exact (hw.and hyw).mono fun w hw => fragmentTranslatedConfiguration_rebase Y ν hSep hy hSep' hw.1 hw.2

/-- In particular the rebased and original rigid nuclear layouts agree
along any sufficiently short parametrized line from the new origin. -/
theorem eventually_fragmentTranslatedConfiguration_rebase_line
    (Y : Configuration m) (ν : Fin m.nuclei → A) {R R' : ℝ} (hR' : 0 < R')
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R)
    (hSep' : ∀ j k, ν j ≠ ν k → 2 * R' ≤
      dist ((fragmentTranslatedConfiguration Y ν hSep y).val j) ((fragmentTranslatedConfiguration Y ν hSep y).val k))
    (v : FragmentDisplacements A) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      fragmentTranslatedConfiguration (fragmentTranslatedConfiguration Y ν hSep y) ν hSep' (t • v) =
        fragmentTranslatedConfiguration Y ν hSep (y + t • v) := by
  have hT : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    have h0 : ContinuousAt (fun t : ℝ => t • v) 0 := h.continuousAt
    simpa only [ContinuousAt, zero_smul] using h0
  exact hT.eventually (eventually_fragmentTranslatedConfiguration_rebase Y ν hR' hSep hy hSep')

/-- The translated centre family has an attained minimum separation between
half and twice the old minimum. -/
theorem exists_shiftedFragmentCentres_minimum [Nontrivial A] (c : A → Spatial) {r : ℝ} (hr : 0 < r)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hAt : ∃ a b, a ≠ b ∧ dist (c a) (c b) = r) (y : FragmentDisplacements A) (hy : ‖y‖ ≤ r / 4) :
    let c' (a : A) := c a + fragmentBlockDisplacement y a
    ∃ r' : ℝ, r / 2 ≤ r' ∧ r' ≤ 2 * r ∧ (∀ a b, a ≠ b → r' ≤ dist (c' a) (c' b)) ∧
      ∃ a b, a ≠ b ∧ dist (c' a) (c' b) = r' := by
  classical
  let c' (a : A) := c a + fragmentBlockDisplacement y a
  let P : Finset (A × A) := Finset.univ.filter fun p => p.1 ≠ p.2
  obtain ⟨a₀, b₀, hNe, hDist⟩ := hAt
  have hMem (a b : A) (hab : a ≠ b) : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  obtain ⟨p, hp, hMin⟩ := Finset.exists_min_image P (fun p => dist (c' p.1) (c' p.2))
    ⟨(a₀, b₀), hMem a₀ b₀ hNe⟩
  have hpNe : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  let r' := dist (c' p.1) (c' p.2)
  have hChange (a b : A) : |dist (c' a) (c' b) - dist (c a) (c b)| ≤ 2 * ‖y‖ := by
    simpa only [Real.dist_eq, c'] using dist_dist_shiftedFragmentCentres_le c y a b
  refine ⟨r', ?_, ?_, fun a b hab => hMin (a, b) (hMem a b hab), p.1, p.2, hpNe, rfl⟩
  · have hLo := (abs_le.mp (hChange p.1 p.2)).1
    change -(2 * ‖y‖) ≤ r' - dist (c p.1) (c p.2) at hLo
    linarith only [hLo, hSep p.1 p.2 hpNe, hy]
  · have hHi := (abs_le.mp (hChange a₀ b₀)).2
    have h0 : r' ≤ dist (c' a₀) (c' b₀) := hMin (a₀, b₀) (hMem a₀ b₀ hNe)
    linarith only [h0, hHi, hDist, hy, hr]

set_option maxHeartbeats 2400000 in
/-- A single lower bound on the original separation makes the small rigid
translation geometry uniform over compact internal nuclear shapes. The
rebased chart preserves every shape and agrees locally with the old chart. -/
theorem exists_uniform_groundFragmentTranslationExitGeometry_on_compact [Nontrivial A]
    (m : Molecule) (ν : Fin m.nuclei → A)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ ρ > 0, ρ ≤ 1 / 16 → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : A → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) → (∃ a b, a ≠ b ∧ dist (c a) (c b) = r) →
      ∃ hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k),
      ∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      let Z := fragmentTranslatedConfiguration Y ν hSep y
      let c' (a : A) := c a + fragmentBlockDisplacement y a
      (∀ a, nuclearFragmentConfiguration m Z ν a = translate (nuclearFragment m ν a) (c' a) (Q a)) ∧
      ∃ r' : ℝ, 0 < r' ∧ r / 2 ≤ r' ∧ r' ≤ 2 * r ∧
        (∀ a b, a ≠ b → r' ≤ dist (c' a) (c' b)) ∧ (∃ a b, a ≠ b ∧ dist (c' a) (c' b) = r') ∧
        (∀ j, dist (Z.val j) (c' (ν j)) ≤ r' / 8) ∧
        ∃ hSep' : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r') ≤ dist (Z.val j) (Z.val k),
          ∀ᶠ w in 𝓝 (0 : FragmentDisplacements A),
            fragmentTranslatedConfiguration Z ν hSep' w = fragmentTranslatedConfiguration Y ν hSep (y + w) := by
  obtain ⟨B, _, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let R := max 1 (16 * B)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨R, hR, fun r hr ρ hρ hρmax Q hQ Y c hY hCentres hAt => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hB : 16 * B ≤ r := (le_max_right _ _).trans hr
  have hSmall (s : ℝ) (hs : 0 ≤ s) : 2 * (2 * ρ * s) ≤ s / 4 := by
    linarith only [mul_le_mul_of_nonneg_right hρmax hs]
  have hNuc := nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hY
  have hSep (j k : Fin m.nuclei) (hjk : ν j ≠ ν k) : 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k) :=
    distance_between_closedBalls (by linarith only [hCentres (ν j) (ν k) hjk, hB, hSmall r hr₀.le, hr₀])
      (hNuc j) (hNuc k)
  refine ⟨hSep, fun y hy => ?_⟩
  let Z := fragmentTranslatedConfiguration Y ν hSep y
  let c' (a : A) := c a + fragmentBlockDisplacement y a
  have hZ (a : A) : nuclearFragmentConfiguration m Z ν a = translate (nuclearFragment m ν a) (c' a) (Q a) :=
    nuclearFragmentConfiguration_fragmentTranslatedConfiguration Y ν c Q hY hSep hy a
  have hyNorm : ‖y‖ < 2 * ρ * r := by simpa only [mem_ball, dist_zero_right] using hy
  have hySmall : ‖y‖ ≤ r / 4 := by linarith only [hyNorm, hSmall r hr₀.le, hr₀]
  obtain ⟨r', hLo, hHi, hCentres', hAt'⟩ := exists_shiftedFragmentCentres_minimum c hr₀ hCentres hAt y hySmall
  have hr' : 0 < r' := (by positivity : 0 < r / 2).trans_le hLo
  have hB' : B ≤ r' / 8 := by linarith only [hB, hLo]
  have hNuc' := nuclei_mem_translated_cluster_balls m ν Q Z c' (hRadius Q hQ) hZ
  have hSep' (j k : Fin m.nuclei) (hjk : ν j ≠ ν k) : 2 * (2 * ρ * r') ≤ dist (Z.val j) (Z.val k) :=
    distance_between_closedBalls
      (by linarith only [hCentres' (ν j) (ν k) hjk, hB', hSmall r' hr'.le, hr'])
      (hNuc' j) (hNuc' k)
  refine ⟨hZ, r', hr', hLo, hHi, hCentres', hAt', fun j => (mem_closedBall.mp (hNuc' j)).trans hB', hSep', ?_⟩
  exact eventually_fragmentTranslatedConfiguration_rebase Y ν (by positivity) hSep hy hSep'

end Isomerization
