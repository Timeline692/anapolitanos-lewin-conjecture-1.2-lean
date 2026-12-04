import Isomerization.MultiClusterCountedSpectatorTransport
import Isomerization.MultiClusterDecoupledTrialUpper
import Isomerization.NuclearSubset

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any finite set of spectator labels admits sites at a prescribed
clearance from both members of the fixed pair and from each other. -/
theorem exists_far_spectator_target_sites {κ : Type*} [Fintype κ]
    (a b : Spatial) (L : ℝ) :
    ∃ target : κ → Spatial, (∀ k, L ≤ dist (target k) a ∧ L ≤ dist (target k) b) ∧
      (Pairwise fun i j => L ≤ dist (target i) (target j)) := by
  obtain ⟨c, hc⟩ := exists_pairwise_separated_labelled_centres (ι := Option κ) (L + dist a b)
  let target (k : κ) := a + (c (some k) - c none)
  refine ⟨target, ?_, ?_⟩
  · intro k
    have hMain : L + dist a b ≤ dist (target k) a := by
      rw [dist_eq_norm]
      change L + dist a b ≤ ‖a + (c (some k) - c none) - a‖
      rw [add_sub_cancel_left, ← dist_eq_norm]
      exact hc (by simp)
    have hTri := dist_triangle (target k) b a
    rw [dist_comm b a] at hTri
    exact ⟨(le_add_of_nonneg_right dist_nonneg).trans hMain, by linarith only [hMain, hTri]⟩
  · intro i j hij
    change L ≤ dist (a + (c (some i) - c none)) (a + (c (some j) - c none))
    rw [dist_add_left, dist_sub_right]
    exact (le_add_of_nonneg_right dist_nonneg).trans (hc (fun h => hij (Option.some.inj h)))

set_option maxHeartbeats 6500000 in
/-- Move the spectators of a buffered close pair to any sufficiently
separated prescribed sites while retaining its original normalized
correlated trial and half the initial inverse-sixth energy margin. -/
theorem uniform_contactPair_spectator_parking_of_buffer
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      ∀ (a b : ι), a ≠ b → dist (c a) (c b) ≤ 2 * s →
      (Pairwise fun i j => s / 2 ≤ dist (c i) (c j)) →
      (∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
        s ^ (24 : ℕ) / 4 ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ 4 * Real.sqrt s) →
      ∀ q : ElectronAllocation ι m.electrons,
      ∀ u : closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) c q),
      closedMass u.val = 1 → ∀ h : ℝ,
      closedFragmentEnergyForm m Y m.electrons u.val < h - γ / s ^ (6 : ℕ) →
      ∀ target : SpectatorOutsidePairIndex a b → Spatial,
      let H := s ^ (24 : ℕ) / 16
      (∀ k, 3 * H ≤ dist (target k) (c a)) →
      (Pairwise fun i j => 2 * H ≤ dist (target i) (target j)) →
      let d := spectatorCentreLayout c a b target
      ∃ W : Configuration m,
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧ d a = c a ∧ d b = c b ∧
        nuclearSubsetConfiguration m W ν {a, b} = nuclearSubsetConfiguration m Y ν {a, b} ∧
        (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
          closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v <
            h - (γ / 2) / s ^ (6 : ℕ) := by
  let M := 2 * (m.electrons : ℝ)
  let C := 2 * (Fintype.card ι : ℝ) * (64 * M ^ (2 : ℕ))
  let S := max 1024 (2 * C / γ)
  refine ⟨S, (by norm_num : (1 : ℝ) ≤ 1024).trans (le_max_left _ _), ?_⟩
  intro s hs Y c hShape a b hab hPair hSep hOther hNuc q u hu h hTrial target H hTargetCore hTargetPair d
  have hsLarge : 1024 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 1024).trans hsLarge
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hsPos : 0 < s := zero_lt_one.trans_le hs₁
  let r := 4 * Real.sqrt s
  have hr : 0 < r := mul_pos (by norm_num) (Real.sqrt_pos.mpr hsPos)
  have hRoot : 32 ≤ Real.sqrt s :=
    Real.le_sqrt_of_sq_le ((by norm_num : (32 : ℝ) ^ (2 : ℕ) ≤ 1024).trans hsLarge)
  have hRadius : 4 * r ≤ s / 2 := by
    have h := mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg s)
    rw [← pow_two, Real.sq_sqrt hs₀] at h
    dsimp only [r]
    linarith only [h]
  have hScale : 2 * s < H := by
    have h := mul_le_mul_of_nonneg_right hsLarge hs₀
    rw [← pow_two] at h
    have hBig := h.trans (pow_le_pow_right₀ hs₁ (by decide : (2 : ℕ) ≤ 24))
    dsimp only [H]
    linarith only [hBig, hsPos]
  have hRadiusH : 4 * r < H :=
    (hRadius.trans (by linarith only [hs₀] : s / 2 ≤ 2 * s)).trans_lt hScale
  obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
  have hOldCore (j : SpectatorOutsidePairIndex a b) : 3 * H ≤ dist (c j.val) (c a) := by
    have hj := hOther j.val a j.property.1 (fun h => j.property.1 h.1) (fun h => j.property.2 h.1)
    dsimp only [H]
    linarith only [hj, pow_nonneg hs₀ 24]
  have hOldPair : Pairwise fun i j : SpectatorOutsidePairIndex a b => 2 * H ≤ dist (c i.val) (c j.val) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hp := hOther i.val j.val hne (fun h => i.property.1 h.1) (fun h => i.property.2 h.1)
    dsimp only [H]
    linarith only [hp, pow_nonneg hs₀ 24]
  let cost := (4 / H) * M ^ (2 : ℕ)
  let n := 2 * Fintype.card (SpectatorOutsidePairIndex a b)
  have hCard : (Fintype.card (SpectatorOutsidePairIndex a b) : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hCnt : (n : ℝ) ≤ 2 * (Fintype.card ι : ℝ) := by
    simp only [n, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left hCard (by norm_num)
  have hCost : (n : ℝ) * cost ≤ (γ / 2) / s ^ (6 : ℕ) := by
    have hBound : (2 * (Fintype.card ι : ℝ)) * cost = C / s ^ (24 : ℕ) := by
      dsimp only [cost, C, H]
      ring
    have hSize : 2 * C / γ ≤ s ^ (18 : ℕ) :=
      ((le_max_right _ _).trans hs).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hs₁ (by decide : (1 : ℕ) ≤ 18)))
    have hSmall : C ≤ (γ / 2) * s ^ (18 : ℕ) := by
      have h := (div_le_iff₀ hγ).mp hSize
      linarith only [h, mul_comm (s ^ (18 : ℕ)) γ]
    refine (mul_le_mul_of_nonneg_right hCnt (show 0 ≤ cost by positivity)).trans (hBound.le.trans ?_)
    apply (div_le_div_iff₀ (pow_pos hsPos _) (pow_pos hsPos _)).mpr
    have hMul := mul_le_mul_of_nonneg_right hSmall (pow_nonneg hs₀ 6)
    rw [mul_assoc (γ / 2) (s ^ (18 : ℕ)), ← pow_add] at hMul
    exact hMul
  have hMargin : closedFragmentEnergyForm m Y m.electrons u.val + (n : ℝ) * cost < h := by
    have hHalf : 0 < (γ / 2) / s ^ (6 : ℕ) := by positivity
    have hEq : γ / s ^ (6 : ℕ) = 2 * ((γ / 2) / s ^ (6 : ℕ)) := by ring
    linarith only [hTrial, hCost, hHalf, hEq]
  obtain ⟨W, hW, hWNuc, _, hPath, v, hv, hvM, hvE⟩ :=
    rigidOccupation_spectator_rearrangement_of_margin m Y ν σ q hσ hr c
      (fun i j hij => hRadius.trans (hSep hij)) hNuc u hu hab hRadiusH (hPair.trans hScale.le)
      target hOldCore hOldPair hTargetCore hTargetPair hMargin
  have hDa : d a = c a := spectatorCentreLayout_left _ _ _ _
  have hDb : d b = c b := spectatorCentreLayout_right _ _ _ _ hab
  have hWShape (j : ι) : nuclearFragmentConfiguration m W ν j = translate (nuclearFragment m ν j) (d j) (Q j) := by
    apply Subtype.ext
    funext i
    have hOld := congrArg (fun X : Configuration (nuclearFragment m ν j) => X.val i) (hShape j)
    change Y.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + c j at hOld
    change W.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + d j
    rw [hW, nuclearFragmentEmbedding_label m ν j i, hOld]
    abel
  have hCore : nuclearSubsetConfiguration m W ν {a, b} = nuclearSubsetConfiguration m Y ν {a, b} := by
    apply Subtype.ext
    funext i
    let j := nuclearSubsetEmbedding m ν ({a, b} : Finset ι) i
    have hj : ν j ∈ ({a, b} : Finset ι) := nuclearSubsetEmbedding_mem m ν _ i
    change W.val j = Y.val j
    have hShift : W.val j = Y.val j + (d (ν j) - c (ν j)) := hW j
    rw [hShift]
    have hLabel := Finset.mem_insert.mp hj
    rcases hLabel with hja | hjb
    · rw [hja, hDa, sub_self, add_zero]
    · rw [Finset.mem_singleton.mp hjb, hDb, sub_self, add_zero]
  refine ⟨W, hWShape, hDa, hDb, hCore, hWNuc, hPath, v, hv, hvM, ?_⟩
  change closedFragmentEnergyForm m W m.electrons v ≤
    closedFragmentEnergyForm m Y m.electrons u.val + (n : ℝ) * cost at hvE
  have hEq : γ / s ^ (6 : ℕ) = 2 * ((γ / 2) / s ^ (6 : ℕ)) := by ring
  linarith only [hvE, hCost, hTrial, hEq]

end Isomerization
