import Isomerization.ClosePairSpectatorPathLift
import Isomerization.ClosePairSpectatorProductLift
import Isomerization.FragmentTrialContinuity
import Isomerization.FragmentSupportedReferenceFactor

open Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxHeartbeats 7000000 in
/-- If supported pair and spectator trials fit a strict reciprocal clearance
budget, moving the spectator outwards preserves a true strict sublevel path.
The exact original pair stays fixed and the departure reaches any clearance. -/
theorem exists_closePairSpectator_radial_departure_of_supported_trials
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    (Y : Configuration m) (Z : Configuration (nuclearFragment m ν k)) (ci ck : Spatial)
    (hShape : nuclearFragmentConfiguration m Y ν k = translate (nuclearFragment m ν k) ck Z)
    {BPair BSpec d : ℝ} (hBPair : 0 ≤ BPair) (hBSpec : 0 ≤ BSpec) (hd : 0 < d)
    (hClear : BPair + BSpec + d ≤ dist ci ck)
    (hPairNuc : ∀ a, dist ((nuclearSubsetConfiguration m Y ν {i, j}).val a) ci ≤ BPair)
    (hSpecNuc : ∀ a, ‖Z.val a‖ ≤ BSpec)
    {ψ : Spinor np} {χ : Spinor ns} (hψ : testState ψ) (hχ : testState χ)
    (hψSupport : ∀ s x, ψ s x ≠ 0 → ∀ a, dist (x a) ci ≤ BPair)
    (hχSupport : ∀ s x, χ s x ≠ 0 → ∀ a, ‖x a‖ ≤ BSpec)
    {E : ℝ}
    (hBudget : fragmentEnergyForm (nuclearSubset m ν {i, j})
        (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
      fragmentEnergyForm (nuclearFragment m ν k) Z ns χ +
      ((np : ℝ) * ns + ((nuclearSubset m ν {i, j}).electrons : ℝ) *
        (nuclearFragment m ν k).electrons) / d < E)
    (L : ℝ) :
    ∃ (z : Spatial) (W : Configuration m), L ≤ ‖z‖ ∧ L ≤ dist z ci ∧
      JoinedIn {X | groundEnergy m X < E} Y W ∧
      nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
      nuclearFragmentConfiguration m W ν k = translate (nuclearFragment m ν k) z Z ∧
      ∀ l, W.val l = Y.val l + if ν l = k then z - ck else 0 := by
  let P := nuclearSubset m ν {i, j}
  let Q := nuclearFragment m ν k
  let U := nuclearSubsetConfiguration m Y ν {i, j}
  let v := ck - ci
  have hv : ‖v‖ = dist ci ck := (dist_eq_norm ck ci).symm.trans (dist_comm _ _)
  have hvPos : 0 < ‖v‖ := by
    rw [hv]
    linarith only [hd, hClear, hBPair, hBSpec]
  let T := max 0 ((L + ‖ci‖) / ‖v‖)
  have hT : 0 ≤ T := le_max_left _ _
  have hReach : L + ‖ci‖ ≤ T * ‖v‖ := (div_le_iff₀ hvPos).mp (le_max_right _ _)
  let z (t : unitInterval) := ci + (1 + (t : ℝ) * T) • v
  have hz : Continuous z := continuous_const.add
    ((continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const)
  have hz₀ : z 0 = ck := by
    change ci + (1 + 0 * T) • (ck - ci) = ck
    rw [zero_mul, add_zero, one_smul, add_comm, sub_add_cancel]
  have hRadial (t : unitInterval) : dist (z t) ci = (1 + (t : ℝ) * T) * ‖v‖ := by
    have hMul : 0 ≤ (t : ℝ) * T := mul_nonneg t.property.1 hT
    rw [dist_eq_norm]
    change ‖ci + (1 + (t : ℝ) * T) • v - ci‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hSep (t : unitInterval) (x : Spatial) (hx : x ∈ closedBall ci BPair)
      (y : Spatial) (hy : y ∈ closedBall (z t) BSpec) : d ≤ dist x y := by
    have hDist : dist ci ck ≤ dist (z t) ci := by
      rw [hRadial, ← hv, add_mul, one_mul]
      have hMul : 0 ≤ (t : ℝ) * T * ‖v‖ := mul_nonneg (mul_nonneg t.property.1 hT) (norm_nonneg _)
      linarith only [hMul]
    have hTri := dist_triangle4 ci x y (z t)
    rw [dist_comm ci (z t), dist_comm ci x] at hTri
    linarith only [hClear, hDist, hTri, mem_closedBall.mp hx, mem_closedBall.mp hy]
  let V (t : unitInterval) := translate Q (z t) Z
  have hV : Continuous V := continuous_translate hz continuous_const
  have hVNuc (t : unitInterval) (a : Fin Q.nuclei) : (V t).val a ∈ closedBall (z t) BSpec := by
    rw [mem_closedBall, dist_eq_norm]
    change ‖Z.val a + z t - z t‖ ≤ BSpec
    rw [add_sub_cancel_right]
    exact hSpecNuc a
  have hDis (t : unitInterval) (a : Fin P.nuclei) (b : Fin Q.nuclei) : U.val a ≠ (V t).val b := by
    intro he
    have h := hSep t (U.val a) (mem_closedBall.mpr (hPairNuc a)) ((V t).val b) (hVNuc t b)
    rw [he, dist_self] at h
    exact hd.not_ge h
  let F (t : unitInterval) := closePairSpectatorConfiguration m ν hik hjk hCover U (V t) (hDis t)
  have hF : Continuous F :=
    continuous_closePairSpectatorConfiguration m ν hik hjk hCover continuous_const hV hDis
  have hCore (t : unitInterval) : nuclearSubsetConfiguration m (F t) ν {i, j} = U :=
    nuclearSubsetConfiguration_closePairSpectator m ν hik hjk hCover U (V t) (hDis t)
  have hSpectator (t : unitInterval) : nuclearFragmentConfiguration m (F t) ν k = V t :=
    nuclearFragmentConfiguration_closePairSpectator m ν hik hjk hCover U (V t) (hDis t)
  have hEnergy (t : unitInterval) : groundEnergy m (F t) < E := by
    have hnPair (l : Fin m.nuclei) (hl : ν l = i ∨ ν l = j) : (F t).val l ∈ closedBall ci BPair := by
      have hRange : l ∈ range (nuclearSubsetEmbedding m ν {i, j}) := by
        rw [nuclearSubsetEmbedding_range]
        simpa only [mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton] using hl
      obtain ⟨a, rfl⟩ := hRange
      rw [← nuclearSubsetConfiguration_apply, hCore t]
      exact mem_closedBall.mpr (hPairNuc a)
    have hnSpec (l : Fin m.nuclei) (hl : ν l = k) : (F t).val l ∈ closedBall (z t) BSpec := by
      have hRange : l ∈ range (nuclearFragmentEmbedding m ν k) := by
        rw [nuclearFragmentEmbedding_range]
        exact hl
      obtain ⟨a, rfl⟩ := hRange
      have hPos := congrArg (fun W : Configuration Q => W.val a) (hSpectator t)
      change (F t).val (nuclearFragmentEmbedding m ν k a) = (V t).val a at hPos
      rw [hPos]
      exact hVNuc t a
    have hE := groundEnergy_le_closePairSpectator_product m (F t) ν hik hjk hCover hCount hψ
      (translateSpinor_testState hχ (z t)) isClosed_closedBall isClosed_closedBall hd
      hnPair hnSpec (hSep t) (fun s x hx a => mem_closedBall.mpr (hψSupport s x hx a))
      (fun s x hx a => mem_closedBall.mpr (translateSpinor_support_le (z t) hχSupport s x hx a))
    rw [hCore t, hSpectator t] at hE
    change groundEnergy m (F t) ≤ fragmentEnergyForm P U np ψ +
      fragmentEnergyForm Q (translate Q (z t) Z) ns (translateSpinor (z t) χ) + _ at hE
    rw [fragmentEnergyForm_translate Q Z (z t) hχ] at hE
    exact hE.trans_lt hBudget
  have hSource : F 0 = Y := configuration_eq_of_closePairSpectator_projections m ν hik hjk hCover
    (hCore 0) ((hSpectator 0).trans (by
      change translate Q (z 0) Z = _
      rw [hz₀]
      exact hShape.symm))
  have hEndDist : L + ‖ci‖ ≤ dist (z 1) ci := by
    rw [hRadial]
    change L + ‖ci‖ ≤ (1 + 1 * T) * ‖v‖
    rw [one_mul, add_mul, one_mul]
    linarith only [hReach, norm_nonneg v]
  have hEndNorm : L ≤ ‖z 1‖ := by
    have hTriangle := dist_triangle (z 1) 0 ci
    rw [dist_zero_right, dist_zero_left] at hTriangle
    linarith only [hTriangle, hEndDist]
  have hJoin : JoinedIn {X | groundEnergy m X < E} Y (F 1) :=
    ⟨⟨⟨F, hF⟩, hSource, rfl⟩, hEnergy⟩
  refine ⟨z 1, F 1, hEndNorm, (le_add_of_nonneg_right (norm_nonneg _)).trans hEndDist,
    hJoin, hCore 1, hSpectator 1, ?_⟩
  intro l
  by_cases hl : ν l = k
  · have hRange : l ∈ range (nuclearFragmentEmbedding m ν k) := by
      rw [nuclearFragmentEmbedding_range]
      exact hl
    obtain ⟨a, ha⟩ := hRange
    have hOld := congrArg (fun W : Configuration Q => W.val a) hShape
    have hNew := congrArg (fun W : Configuration Q => W.val a) (hSpectator 1)
    change Y.val (nuclearFragmentEmbedding m ν k a) = Z.val a + ck at hOld
    change (F 1).val (nuclearFragmentEmbedding m ν k a) = Z.val a + z 1 at hNew
    rw [ha] at hOld hNew
    rw [hNew, hOld, if_pos hl]
    abel
  · have hLabel : ν l = i ∨ ν l = j := (hCover (ν l)).elim Or.inl (fun h => h.elim Or.inr (fun h => (hl h).elim))
    have hRange : l ∈ range (nuclearSubsetEmbedding m ν {i, j}) := by
      rw [nuclearSubsetEmbedding_range]
      simpa only [mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton] using hLabel
    obtain ⟨a, ha⟩ := hRange
    have hPos := congrArg (fun W : Configuration P => W.val a) (hCore 1)
    change (F 1).val (nuclearSubsetEmbedding m ν {i, j} a) =
      Y.val (nuclearSubsetEmbedding m ν {i, j} a) at hPos
    rw [ha] at hPos
    rw [hPos, if_neg hl, add_zero]

set_option maxHeartbeats 4500000 in
/-- A new pair with an inverse-sixth supported gain retains its strict
margin while the former companion leaves from a sixteenth-power clearance.
The spectator trial is chosen at the same scale from its isolated fragment. -/
theorem exists_closePairSpectator_radial_departure_of_sixteenth_power
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons) (hns : 0 < ns)
    (hnsZ : ns ≤ (nuclearFragment m ν k).electrons)
    (Z : Configuration (nuclearFragment m ν k)) {α : ℝ} (hα : 0 < α) :
    ∃ z₀ : ℝ, 8 ≤ z₀ ∧ ∀ z ≥ z₀,
      ∀ (Y : Configuration m) (ci ck : Spatial),
      nuclearFragmentConfiguration m Y ν k = translate (nuclearFragment m ν k) ck Z →
      z ^ (16 : ℕ) ≤ dist ci ck →
      (∀ a, dist ((nuclearSubsetConfiguration m Y ν {i, j}).val a) ci ≤ 2 * z) →
      ∀ (D : ℝ) (ψ : Spinor np), testState ψ →
      (∀ s x, ψ s x ≠ 0 → ∀ a, dist (x a) ci ≤ 2 * z) →
      fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ <
        D - α / z ^ (6 : ℕ) →
      ∀ L : ℝ, ∃ (w : Spatial) (W : Configuration m), L ≤ ‖w‖ ∧ L ≤ dist w ci ∧
        JoinedIn {X | groundEnergy m X < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns} Y W ∧
        nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
        nuclearFragmentConfiguration m W ν k = translate (nuclearFragment m ν k) w Z ∧
        ∀ l, W.val l = Y.val l + if ν l = k then w - ck else 0 := by
  let P := nuclearSubset m ν {i, j}
  let Q := nuclearFragment m ν k
  let C := (np : ℝ) * ns + (P.electrons : ℝ) * Q.electrons
  obtain ⟨B, _, hTrial⟩ := exists_supported_singleFragment_trial_polynomial_margin
    Q Z hns hnsZ (κ := 1 / 4) (α := α / 4) (by norm_num) (by positivity) 6
  let z₀ := max 8 (max B (max ‖Z.val‖ (8 * C / α)))
  refine ⟨z₀, le_max_left _ _, fun z hz Y ci ck hShape hFar hNuc D ψ hψ hψA hPairE L => ?_⟩
  have hzEight : 8 ≤ z := (le_max_left _ _).trans hz
  have hzOne : 1 ≤ z := (by norm_num : (1 : ℝ) ≤ 8).trans hzEight
  have hzPos : 0 < z := zero_lt_one.trans_le hzOne
  have hzRest : max B (max ‖Z.val‖ (8 * C / α)) ≤ z := (le_max_right _ _).trans hz
  have hzLast : max ‖Z.val‖ (8 * C / α) ≤ z := (le_max_right _ _).trans hzRest
  have hzB : B ≤ z := (le_max_left _ _).trans hzRest
  have hSpecNuc (a : Fin Q.nuclei) : ‖Z.val a‖ ≤ z :=
    (norm_le_pi_norm Z.val a).trans ((le_max_left _ _).trans hzLast)
  obtain ⟨χ, hχ, hχSupp, hχE⟩ := hTrial z hzB 0
  have hχA (s x) (hx : χ s x ≠ 0) (a : Fin ns) : ‖x a‖ ≤ z := by
    have ha := hχSupp s x hx a
    rw [dist_zero_right, show 4 * (1 / 4 * z) = z by ring] at ha
    exact ha.le
  have hZero : translate Q 0 Z = Z := by
    apply Subtype.ext
    funext a
    exact add_zero _
  have hQuarter : α / 4 / z ^ (6 : ℕ) = α / (4 * z ^ (6 : ℕ)) := by rw [div_div]
  rw [hZero, hQuarter] at hχE
  have hWide : 8 * z ≤ z ^ (16 : ℕ) := by
    have h := mul_le_mul_of_nonneg_right hzEight hzPos.le
    rw [← pow_two] at h
    exact h.trans (pow_le_pow_right₀ hzOne (by decide))
  have hClear : 2 * z + z + z ^ (16 : ℕ) / 2 ≤ dist ci ck := by
    linarith only [hFar, hWide, hzPos]
  have hS : 8 * C / α ≤ z ^ (10 : ℕ) :=
    ((le_max_right _ _).trans hzLast).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ hzOne (by decide : (1 : ℕ) ≤ 10)))
  have hMul : 8 * C * z ^ (6 : ℕ) ≤ α * z ^ (16 : ℕ) := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp hS) (pow_nonneg hzPos.le 6)
    rw [mul_comm (z ^ (10 : ℕ)) α, mul_assoc α, ← pow_add] at h
    exact h
  have hC : C / (z ^ (16 : ℕ) / 2) ≤ α / (4 * z ^ (6 : ℕ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      C * (4 * z ^ (6 : ℕ)) = (8 * C * z ^ (6 : ℕ)) / 2 := by ring
      _ ≤ (α * z ^ (16 : ℕ)) / 2 := div_le_div_of_nonneg_right hMul (by norm_num)
      _ = α * (z ^ (16 : ℕ) / 2) := by ring
  have hFour : α / z ^ (6 : ℕ) = 4 * (α / (4 * z ^ (6 : ℕ))) := by
    rw [← hQuarter, ← mul_div_assoc]
    ring
  have hPos : 0 < α / (4 * z ^ (6 : ℕ)) := by positivity
  have hBudget : fragmentEnergyForm P (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
      fragmentEnergyForm Q Z ns χ + C / (z ^ (16 : ℕ) / 2) < D + fragmentGroundEnergy Q Z ns := by
    rw [hFour] at hPairE
    linarith only [hPairE, hχE, hC, hPos]
  exact exists_closePairSpectator_radial_departure_of_supported_trials m ν hik hjk hCover
    hCount Y Z ci ck hShape (by positivity) hzPos.le (by positivity) hClear hNuc hSpecNuc
    hψ hχ hψA hχA hBudget L

end Isomerization
