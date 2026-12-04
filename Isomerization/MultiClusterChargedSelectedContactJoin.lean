import Isomerization.ChargedInsertionScales
import Isomerization.MultiClusterChargedReferenceConnection
import Isomerization.MultiClusterOppositeNeutralInsertion

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

theorem chargeProduct_le_neg_one_of_neg {A B a b : ℕ}
    (h : ((A : ℝ) - a) * ((B : ℝ) - b) < 0) : ((A : ℝ) - a) * ((B : ℝ) - b) ≤ -1 := by
  have hInt : ((A : ℤ) - a) * ((B : ℤ) - b) < 0 := by exact_mod_cast h
  have hOne : ((A : ℤ) - a) * ((B : ℤ) - b) ≤ -1 := by omega
  exact_mod_cast hOne

set_option maxHeartbeats 10000000 in
/-- A charged selected occupation at isolated first contact joins its
attractive-pair reference. A neutral first partner is handled by
inserting an oppositely charged spectator with the buffered trial. -/
theorem exists_chargedFirstContact_join_of_reference
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {G L γ : ℝ} (hG : 1 ≤ G) (hγ : 0 < γ) (ref : Configuration m) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let Opt (q : ElectronAllocation ι m.electrons) :=
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E
    let charge (q : ElectronAllocation ι m.electrons) (j : ι) : ℝ :=
      ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    (∀ (q : ElectronAllocation ι m.electrons) (i j : ι), Opt q → charge q i * charge q j ≤ -1 →
      ∀ r ≥ L, ∀ (Y : Configuration m) (c : ι → Spatial),
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q → c ∈ separatedPairCentreLayouts i j r G →
        JoinedIn {Z | groundEnergy m Z < E} Y ref) →
    ∃ S : ℝ, ∀ s ≥ S, 1 ≤ s → ∀ (W : Configuration m) (d : ι → Spatial)
      (q : ElectronAllocation ι m.electrons) (a b : ι),
      (W, d) ∈ fixedShapeCentreLayouts m ν Q → Opt q → a ≠ b → charge q a ≠ 0 →
      (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
        s ^ (24 : ℕ) / 4 ≤ dist (d j) (d k)) →
      ((charge q a * charge q b < 0 ∧ dist (d a) (d b) = s) ∨
        (charge q b = 0 ∧ (Pairwise fun j k => s / 2 ≤ dist (d j) (d k)) ∧
          dist (d a) (d b) ≤ 2 * s ∧ (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
          ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
            closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < E - γ / s ^ (6 : ℕ))) →
      JoinedIn {Z | groundEnergy m Z < E} W ref := by
  intro E Opt charge hRef
  let P : ℝ := (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
  let n : ℝ := 2 * Fintype.card ι
  have hP : 0 ≤ P := sq_nonneg _
  obtain ⟨S, _, hScales⟩ := exists_chargedInsertion_scales P n G L γ hP hG hγ
  refine ⟨max S (4 * G), ?_⟩
  intro s hSB hs W d q a b hW hOpt hab ha hFar hCases
  let radius := 4 * Real.sqrt s
  let distance := (17 + 64 * P) * Real.sqrt s
  let H := s ^ (24 : ℕ) / 16
  obtain ⟨hRadius, hrDist, hrH, htH, hScale, hHs, hDistL, hDistG, hBudget⟩ :=
    hScales s ((le_max_left _ _).trans hSB)
  have hDg : distance ≤ s / 2 := by
    have hPos : 0 ≤ distance := le_trans (by positivity : 0 ≤ 4 * radius) hrDist.le
    exact (le_mul_of_one_le_left hPos hG).trans hDistG
  rcases hCases with ⟨hOpp, hPair⟩ | ⟨hb, hNear, hCore, hNuc, v, hv, hm, hvE⟩
  · have hGs : G * s ≤ s ^ (24 : ℕ) / 4 := by
      have h := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hSB) (zero_le_one.trans hs)).trans
        (show s * s ≤ s ^ (24 : ℕ) by rw [← pow_two]; exact pow_le_pow_right₀ hs (by decide))
      linarith only [h]
    have hDominant : d ∈ separatedPairCentreLayouts a b s G := by
      refine ⟨hPair, fun j k hjk h₁ h₂ => hGs.trans (hFar j k hjk ?_ ?_)⟩
      · rintro ⟨rfl, rfl⟩; exact h₁ rfl
      · rintro ⟨rfl, rfl⟩; exact h₂ rfl
    exact hRef q a b hOpt (chargeProduct_le_neg_one_of_neg hOpp)
      s (hDistL.trans (hDg.trans (by linarith only [hs]))) W d hW hDominant
  · obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
    have hSepRadius : Pairwise fun j k => 4 * radius ≤ dist (d j) (d k) :=
      fun j k hjk => (hrDist.le.trans hDg).trans (hNear hjk)
    have hHpos : 0 ≤ H := le_trans (by positivity : 0 ≤ 4 * radius) hrH.le
    have hHfour : s ^ (24 : ℕ) / 4 = 4 * H := by dsimp only [H]; ring
    have hCoreFar (k : SpectatorOutsidePairIndex a b) : 3 * H ≤ dist (d k.val) (d a) := by
      have hF := hFar k.val a k.property.1 (fun h => k.property.1 h.1) (fun h => k.property.2 h.1)
      rw [hHfour] at hF
      linarith only [hF, hHpos]
    have hSpectatorFar : Pairwise fun j k : SpectatorOutsidePairIndex a b =>
        2 * H ≤ dist (d j.val) (d k.val) := by
      intro j k hjk
      have hF := hFar j.val k.val (fun h => hjk (Subtype.ext h))
        (fun h => j.property.1 h.1) (fun h => j.property.2 h.1)
      rw [hHfour] at hF
      linarith only [hF, hHpos]
    have hnBound : ((2 * Fintype.card (SpectatorOutsidePairIndex a b) : ℕ) : ℝ) ≤ n := by
      dsimp only [n]
      exact_mod_cast (Nat.mul_le_mul_left 2 (Fintype.card_le_of_injective _ Subtype.val_injective))
    have hMargin : closedFragmentEnergyForm m W m.electrons v +
        (((2 * Fintype.card (SpectatorOutsidePairIndex a b) : ℕ) : ℝ) + 1) * (4 / H) * P < E := by
      change closedFragmentEnergyForm m W m.electrons v < E - γ / s ^ (6 : ℕ) at hvE
      change (n + 1) * (4 / H) * P < γ / (2 * s ^ (6 : ℕ)) at hBudget
      have hBudget' : (((2 * Fintype.card (SpectatorOutsidePairIndex a b) : ℕ) : ℝ) + 1) * (4 / H) * P ≤
          (n + 1) * (4 / H) * P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add_right hnBound 1) (div_nonneg (by norm_num) hHpos)) hP
      have hHalf : γ / (2 * s ^ (6 : ℕ)) ≤ γ / s ^ (6 : ℕ) :=
        div_le_div_of_nonneg_left hγ.le (by positivity) (by linarith only [show 0 ≤ s ^ (6 : ℕ) by positivity])
      have hCost := (hBudget'.trans hBudget.le).trans hHalf
      exact (add_lt_add_of_lt_of_le hvE hCost).trans_eq (sub_add_cancel _ _)
    obtain ⟨k, W', d', hka, _, hOpp, _, _, hTouch, _, _, hPlace, hMove, hRem, _⟩ :=
      rigidOccupation_insert_opposite_of_chargedNeutral_margin_with_separation m W ν σ q hσ
        hRadius d hSepRadius hNuc ⟨v, hv⟩ hm hab ha hb hrDist hrH htH hScale
        (hCore.trans hHs) hCoreFar hSpectatorFar (by simpa only [P, mul_assoc] using hMargin)
    have hW' : (W', d') ∈ fixedShapeCentreLayouts m ν Q := by
      intro j
      apply Subtype.ext
      funext l
      have hPos := congrArg (fun Z : Configuration (nuclearFragment m ν j) => Z.val l) (hW j)
      change W.val (nuclearFragmentEmbedding m ν j l) = (Q j).val l + d j at hPos
      change W'.val (nuclearFragmentEmbedding m ν j l) = (Q j).val l + d' j
      rw [hPlace, nuclearFragmentEmbedding_label m ν j l, hPos]
      abel
    have hDominant : d' ∈ separatedPairCentreLayouts a k distance G := by
      refine ⟨(dist_comm _ _).trans hTouch, fun j l hjl h₁ h₂ => ?_⟩
      have hSep := hRem j l hjl (fun h => h₁ (Prod.ext h.1 h.2)) (fun h => h₂ (Prod.ext h.1 h.2))
      exact hDistG.trans ((le_min (by linarith only [hHs, hs]) (hNear hab)).trans hSep)
    exact hMove.trans (hRef q a k hOpt (by simpa only [mul_comm] using hOpp)
      distance hDistL W' d' hW' hDominant)

end Isomerization
