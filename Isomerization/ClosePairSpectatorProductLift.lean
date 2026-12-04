import Isomerization.ClosePairSpectatorEnergy
import Isomerization.DissociationUpper
import Isomerization.TwoClusterUpper

open Metric Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

private theorem closePairGroup_false_iff_spectator {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hLabels : ∀ a : ι, a = i ∨ a = j ∨ a = k) (a : ι) :
    closePairGroup i j a = false ↔ a = k := by
  rcases hLabels a with rfl | rfl | rfl
  · simp [closePairGroup, hik]
  · simp [closePairGroup, hjk]
  · simp [closePairGroup, hik.symm, hjk.symm]

/-- A smooth pair trial and a disjoint smooth spectator trial give a
normalized antisymmetric trial with the exact total electron count.
Only intergroup repulsions are needed in its upper energy bound. -/
theorem exists_closePairSpectator_product_trial
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hLabels : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {ψ : Spinor np} {χ : Spinor ns} (hψ : testState ψ) (hχ : testState χ)
    {A B : Set Spatial} (hA : IsClosed A) (hB : IsClosed B) {d : ℝ} (hd : 0 < d)
    (hNucPair : ∀ l, ν l = i ∨ ν l = j → Y.val l ∈ A)
    (hNucSpectator : ∀ l, ν l = k → Y.val l ∈ B)
    (hSep : ∀ x ∈ A, ∀ z ∈ B, d ≤ dist x z)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ l, x l ∈ A)
    (hχB : ∀ s x, χ s x ≠ 0 → ∀ l, x l ∈ B) :
    ∃ v : Spinor m.electrons, testState v ∧
      fragmentEnergyForm m Y m.electrons v ≤
        fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
        fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) ns χ +
        ((np : ℝ) * ns + ((nuclearSubset m ν {i, j}).electrons : ℝ) *
          (nuclearFragment m ν k).electrons) / d ∧
      ∀ s x, v s x ≠ 0 → ∃ e : (Fin ns ⊕ Fin np) ≃ Fin m.electrons,
        χ (fun l => s (e (Sum.inl l))) (fun l => x (e (Sum.inl l))) ≠ 0 ∧
        ψ (fun l => s (e (Sum.inr l))) (fun l => x (e (Sum.inr l))) ≠ 0 := by
  let μ := closePairGroup i j ∘ ν
  have hN (l t : Fin m.nuclei) (hl : μ l = false) (ht : μ t = true) :
      d ≤ dist (Y.val l) (Y.val t) := by
    have hl' : ν l = k := (closePairGroup_false_iff_spectator hik hjk hLabels (ν l)).mp hl
    have ht' : ν t = i ∨ ν t = j := by simpa [μ, closePairGroup] using ht
    rw [dist_comm]
    exact hSep _ (hNucPair t ht') _ (hNucSpectator l hl')
  have hSep' (z : Spatial) (hz : z ∈ B) (x : Spatial) (hx : x ∈ A) : d ≤ dist z x := by
    rw [dist_comm]
    exact hSep x hx z hz
  obtain ⟨v, hv, he, hAssignment⟩ := exists_twoCluster_trial_energy_le_with_assignment m Y μ
    ((Nat.add_comm ns np).trans hCount) hχ hψ hB hA hd hN hSep' hχB hψA
  have hRange : Set.range (nuclearFragmentEmbedding m μ false) =
      Set.range (nuclearFragmentEmbedding m ν k) := by
    rw [nuclearFragmentEmbedding_range, nuclearFragmentEmbedding_range]
    ext l
    exact closePairGroup_false_iff_spectator hik hjk hLabels (ν l)
  obtain ⟨e, heq⟩ := exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m μ false) (nuclearFragmentEmbedding m ν k)
    (nuclearFragmentEmbedding m μ false).injective (nuclearFragmentEmbedding m ν k).injective hRange
  have hCharge (l : Fin (nuclearFragment m μ false).nuclei) :
      (nuclearFragment m ν k).charge (e l) = (nuclearFragment m μ false).charge l := by
    simp only [nuclearFragment_charge, heq l]
  have hPos (l : Fin (nuclearFragment m μ false).nuclei) :
      (nuclearFragmentConfiguration m Y ν k).val (e l) =
        (nuclearFragmentConfiguration m Y μ false).val l := by
    simp only [nuclearFragmentConfiguration_apply, heq l]
  have hSpectator := fragmentEnergyForm_reindex_nuclei
    (nuclearFragment m μ false) (nuclearFragment m ν k)
    (nuclearFragmentConfiguration m Y μ false) (nuclearFragmentConfiguration m Y ν k) e hCharge hPos χ
  have hZ := electrons_reindex_nuclei (nuclearFragment m μ false) (nuclearFragment m ν k) e hCharge
  rw [← hSpectator, ← hZ] at he
  refine ⟨v, hv, ?_, hAssignment⟩
  simpa only [add_comm, mul_comm] using he

/-- The physical ground energy is bounded by the pair and spectator trial
energies with the explicit two-group Coulomb error. -/
theorem groundEnergy_le_closePairSpectator_product
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hLabels : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {ψ : Spinor np} {χ : Spinor ns} (hψ : testState ψ) (hχ : testState χ)
    {A B : Set Spatial} (hA : IsClosed A) (hB : IsClosed B) {d : ℝ} (hd : 0 < d)
    (hNucPair : ∀ l, ν l = i ∨ ν l = j → Y.val l ∈ A)
    (hNucSpectator : ∀ l, ν l = k → Y.val l ∈ B)
    (hSep : ∀ x ∈ A, ∀ z ∈ B, d ≤ dist x z)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ l, x l ∈ A)
    (hχB : ∀ s x, χ s x ≠ 0 → ∀ l, x l ∈ B) :
    groundEnergy m Y ≤
      fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
      fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) ns χ +
      ((np : ℝ) * ns + ((nuclearSubset m ν {i, j}).electrons : ℝ) *
        (nuclearFragment m ν k).electrons) / d := by
  obtain ⟨v, hv, he, _⟩ := exists_closePairSpectator_product_trial m Y ν hik hjk hLabels hCount
    hψ hχ hA hB hd hNucPair hNucSpectator hSep hψA hχB
  rw [fragmentEnergyForm_neutral m Y hv] at he
  exact (groundEnergy_le_trial m Y hv).trans he

set_option maxHeartbeats 1800000 in
/-- A compact family of strict pair configurations admits one spectator
separation threshold. A rigidly translated spectator at any greater
distance gives strict full molecular energy at every point of the family. -/
theorem exists_uniform_closePairSpectator_groundEnergy_lt_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hLabels : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {K : Set (Configuration (nuclearSubset m ν {i, j}))} (hK : IsCompact K) (hne : K.Nonempty)
    (Z : Configuration (nuclearFragment m ν k)) (D : ℝ)
    (hBelow : ∀ W ∈ K, fragmentGroundEnergy (nuclearSubset m ν {i, j}) W np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : Configuration m, nuclearSubsetConfiguration m Y ν {i, j} ∈ K →
      ∀ z : Spatial, L ≤ ‖z‖ →
      nuclearFragmentConfiguration m Y ν k = translate (nuclearFragment m ν k) z Z →
      groundEnergy m Y < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns := by
  let P := nuclearSubset m ν {i, j}
  let Q := nuclearFragment m ν k
  obtain ⟨W₀, hW₀, hMax⟩ := hK.exists_isMaxOn hne (fragmentGroundEnergy_continuous P np).continuousOn
  let ε := (D - fragmentGroundEnergy P W₀ np) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr (hBelow W₀ hW₀)) (by norm_num)
  obtain ⟨RP, hRP, hPairTrial⟩ := exists_uniform_fragment_trial_radius_on_compact P hK np hε
  obtain ⟨RQ, hRQ⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val : Continuous (fun W : Configuration P => W.val)).continuousOn
  obtain ⟨χ, hχ, hχE⟩ := exists_trial_near_fragmentGroundEnergy Q Z ns hε
  obtain ⟨RS, _, hχSupp⟩ := exists_core_support_radius hχ
  let B := max (max RP RQ) (max RS ‖Z.val‖)
  have hB : 0 ≤ B := (hRP.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hRPB : RP ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hRQB : RQ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hRSB : RS ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hZB : ‖Z.val‖ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  let cross := (np : ℝ) * ns + (P.electrons : ℝ) * Q.electrons
  have hCross₀ : 0 ≤ cross := by dsimp only [cross]; positivity
  let d := 1 + cross / ε
  have hd : 0 < d := by dsimp only [d]; positivity
  have hCross : cross / d ≤ ε := by
    apply (div_le_iff₀ hd).mpr
    calc
      _ ≤ ε + cross := le_add_of_nonneg_left hε.le
      _ = ε * d := by
        dsimp only [d]
        rw [mul_add, mul_one, mul_comm ε (cross / ε), div_mul_cancel₀ _ hε.ne']
  refine ⟨2 * B + d, by positivity, ?_⟩
  intro Y hY z hz hShape
  let W := nuclearSubsetConfiguration m Y ν {i, j}
  obtain ⟨ψ, hψ, hψE, hψSupp⟩ := hPairTrial W hY
  have hPairE : fragmentEnergyForm P W np ψ < D - 3 * ε := by
    have hWMax : fragmentGroundEnergy P W np ≤ fragmentGroundEnergy P W₀ np := hMax hY
    have hGap : 4 * ε = D - fragmentGroundEnergy P W₀ np := by dsimp only [ε]; ring
    linarith only [hψE, hWMax, hGap]
  have hSpecE : fragmentEnergyForm Q (nuclearFragmentConfiguration m Y ν k) ns (translateSpinor z χ) <
      fragmentGroundEnergy Q Z ns + ε := by
    rw [hShape, fragmentEnergyForm_translate Q Z z hχ]
    exact hχE
  have hPairNuc (l : Fin m.nuclei) (hl : ν l = i ∨ ν l = j) : Y.val l ∈ closedBall 0 B := by
    have hMem : l ∈ range (nuclearSubsetEmbedding m ν {i, j}) := by
      rw [nuclearSubsetEmbedding_range]
      simpa only [mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton] using hl
    obtain ⟨t, rfl⟩ := hMem
    rw [mem_closedBall, dist_zero_right, ← nuclearSubsetConfiguration_apply]
    exact (norm_le_pi_norm W.val t).trans ((hRQ W hY).trans hRQB)
  have hSpecNuc (l : Fin m.nuclei) (hl : ν l = k) : Y.val l ∈ closedBall z B := by
    have hMem : l ∈ range (nuclearFragmentEmbedding m ν k) := by
      rw [nuclearFragmentEmbedding_range]
      exact hl
    obtain ⟨t, rfl⟩ := hMem
    have hPos := congrArg (fun W : Configuration Q => W.val t) hShape
    change Y.val (nuclearFragmentEmbedding m ν k t) = Z.val t + z at hPos
    rw [mem_closedBall, hPos, dist_eq_norm, add_sub_cancel_right]
    exact (norm_le_pi_norm Z.val t).trans hZB
  have hSep (x : Spatial) (hx : x ∈ closedBall (0 : Spatial) B)
      (y : Spatial) (hy : y ∈ closedBall z B) : d ≤ dist x y :=
    distance_between_closedBalls (by simpa only [dist_zero_left] using hz) hx hy
  have hLift := groundEnergy_le_closePairSpectator_product m Y ν hik hjk hLabels hCount hψ
    (translateSpinor_testState hχ z) isClosed_closedBall isClosed_closedBall hd hPairNuc hSpecNuc hSep
    (fun s x hx l => mem_closedBall.mpr (by rw [dist_zero_right]; exact (hψSupp s x hx l).trans hRPB))
    (fun s x hx l => mem_closedBall.mpr ((translateSpinor_support_le z hχSupp s x hx l).trans hRSB))
  change groundEnergy m Y ≤ fragmentEnergyForm P W np ψ +
    fragmentEnergyForm Q (nuclearFragmentConfiguration m Y ν k) ns (translateSpinor z χ) + cross / d at hLift
  linarith only [hLift, hPairE, hSpecE, hCross, hε]

end Isomerization
