import Isomerization.ClosePairSpectatorProductLift
import Isomerization.FragmentCoreSupportMargin
import Isomerization.Scales

open Metric Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- A supported close-pair gain lifts to the actual molecular ground
energy uniformly in the spectator shape and at all power-separated
spectator positions. -/
theorem uniform_groundEnergy_lt_of_supported_closePair_trial_powerSeparated_spectator
    (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons) (hns : 0 < ns)
    (hnsZ : ns ≤ (nuclearFragment m ν k).electrons)
    {K : Set (Configuration (nuclearFragment m ν k))} (hK : IsCompact K) (hne : K.Nonempty)
    {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ d ≥ L, ∀ Z ∈ K, ∀ (Y : Configuration m) (ci cj z : Spatial),
      dist ci cj = d → η * d ^ 24 ≤ dist ci z →
      nuclearFragmentConfiguration m Y ν k = translate (nuclearFragment m ν k) z Z →
      (∀ a, ν a = i ∨ ν a = j → dist (Y.val a) ci ≤ 2 * d) →
      ∀ (H : ℝ) (ψ : Spinor np), testState ψ →
      (∀ s x, ψ s x ≠ 0 → ∀ a, dist (x a) ci < d / 8 ∨ dist (x a) cj < d / 8) →
      fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ <
        H - α / d ^ 6 →
      groundEnergy m Y < H + fragmentGroundEnergy (nuclearFragment m ν k) Z ns - (α / 2) / d ^ 6 := by
  let Q := nuclearFragment m ν k
  let P := nuclearSubset m ν {i, j}
  let cross := (np : ℝ) * ns + (P.electrons : ℝ) * Q.electrons
  have hCross : 0 ≤ cross := by dsimp only [cross]; positivity
  have hαquarter : 0 < α / 4 := by positivity
  obtain ⟨L₀, hL₀, hSpectator⟩ :=
    uniform_exists_supported_fragmentTrial_nearGroundEnergy_on_compact Q hns hnsZ hK hne hαquarter
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val : Continuous (fun Z : Configuration Q => Z.val)).continuousOn
  let C := (2 * cross / η) / (α / 4)
  let L := max L₀ (max B (max (6 / η) (C + 1)))
  refine ⟨L, hL₀.trans (le_max_left _ _), ?_⟩
  intro d hd Z hZ Y ci cj z hNear hFar hShape hPairNuc H ψ hψ hψSupport hψEnergy
  have hdL₀ : L₀ ≤ d := (le_max_left _ _).trans hd
  have hd₁ := hL₀.trans hdL₀
  have hd₀ := zero_lt_one.trans_le hd₁
  have hdB : B ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdη : 6 / η ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
  have hLarge : C < d := (lt_add_of_pos_right C zero_lt_one).trans_le
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hd)))
  let D := dist ci z
  have hD : 0 < D := (show 0 < η * d ^ 24 by positivity).trans_le hFar
  have hEtaD : 6 ≤ η * d := by
    simpa only [mul_comm] using (div_le_iff₀ hη).mp hdη
  have hFarLinear : 6 * d ≤ D := calc
    _ ≤ (η * d) * d := mul_le_mul_of_nonneg_right hEtaD hd₀.le
    _ = η * d ^ 2 := by ring
    _ ≤ η * d ^ 24 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd₁ (by decide)) hη.le
    _ ≤ D := hFar
  obtain ⟨χ, hχ, hχSupport, hχEnergy⟩ := hSpectator d hdL₀ Z hZ z
  have hSpectatorNuc (a : Fin m.nuclei) (ha : ν a = k) : Y.val a ∈ closedBall z d := by
    have hMem : a ∈ range (nuclearFragmentEmbedding m ν k) := by
      rw [nuclearFragmentEmbedding_range]
      exact ha
    obtain ⟨b, rfl⟩ := hMem
    have hPosition := congrArg (fun W : Configuration Q => W.val b) hShape
    change Y.val (nuclearFragmentEmbedding m ν k b) = Z.val b + z at hPosition
    rw [mem_closedBall, hPosition, dist_eq_norm, add_sub_cancel_right]
    exact (norm_le_pi_norm Z.val b).trans ((hB Z hZ).trans hdB)
  have hSep (x : Spatial) (hx : x ∈ closedBall ci (2 * d)) (w : Spatial)
      (hw : w ∈ closedBall z d) : D / 2 ≤ dist x w := by
    have hTriangle := dist_triangle4 ci x w z
    rw [dist_comm ci x] at hTriangle
    change D ≤ _ at hTriangle
    linarith only [hTriangle, mem_closedBall.mp hx, mem_closedBall.mp hw, hFarLinear]
  have hPairSupport (s x) (hx : ψ s x ≠ 0) (a) : x a ∈ closedBall ci (2 * d) := by
    rcases hψSupport s x hx a with ha | ha
    · exact mem_closedBall.mpr (by linarith only [ha, hd₀])
    · have hTriangle := dist_triangle (x a) cj ci
      rw [dist_comm cj ci, hNear] at hTriangle
      exact mem_closedBall.mpr (by linarith only [ha, hTriangle, hd₀])
  have hLift := groundEnergy_le_closePairSpectator_product m Y ν hik hjk hCover hCount hψ hχ
    isClosed_closedBall isClosed_closedBall (half_pos hD)
    (fun a ha => mem_closedBall.mpr (hPairNuc a ha)) hSpectatorNuc hSep hPairSupport
    (fun s x hx a => mem_closedBall.mpr (by linarith only [hχSupport s x hx a, hd₀]))
  change groundEnergy m Y ≤
    fragmentEnergyForm P (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
      fragmentEnergyForm Q (nuclearFragmentConfiguration m Y ν k) ns χ + cross / (D / 2) at hLift
  rw [hShape] at hLift
  have hError : cross / (D / 2) < (α / 4) / d ^ 6 := calc
    _ = (2 * cross) / D := by field_simp [hD.ne']
    _ ≤ (2 * cross) / (η * d ^ 24) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hFar
    _ = (2 * cross / η) / d ^ 24 := by rw [div_div]
    _ < _ := spectator_error_lt_margin hαquarter hd₁ hLarge
  have hQuarterDiv : (α / 4) / d ^ 6 = (α / d ^ 6) / 4 := by ring
  have hHalfDiv : (α / 2) / d ^ 6 = (α / d ^ 6) / 2 := by ring
  rw [hHalfDiv]
  rw [hQuarterDiv] at hχEnergy hError
  linarith only [hLift, hψEnergy, hχEnergy, hError]

end Isomerization
