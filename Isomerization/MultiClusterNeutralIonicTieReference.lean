import Isomerization.ClosePairNeutralFullReferenceLayout
import Isomerization.ClosePairNeutralReferenceRay
import Isomerization.MultiClusterChargedReferenceConnection

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 7800000 in
/-- If neutral and charged optimal occupations coexist, their physical
references can use the same nuclear configuration. The reference here
has an isolated strict neutral pair and belongs to the common charged
strict component for every optimal occupation's dominant opposite pair. -/
theorem exists_charged_reference_with_strict_neutral_pair_at_tie
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hNeutral : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (q₀ : ElectronAllocation ι m.electrons)
    (hOpt₀ : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q₀.val j)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hIonic₀ : q₀ ≠ neutralFragmentAllocation m ν) (Rpair : ℝ) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let Opt (q : ElectronAllocation ι m.electrons) :=
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E
    let charge (q : ElectronAllocation ι m.electrons) (j : ι) : ℝ :=
      ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    ∃ G L : ℝ, 1 ≤ G ∧ 1 ≤ L ∧ ∃ (a b : ι) (W : Configuration m) (d : ι → Spatial),
      a ≠ b ∧ Rpair ≤ dist (d a) (d b) ∧
      (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧ groundEnergy m W < E ∧
      groundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m W ν {a, b}) <
        fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
        fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons ∧
      ∀ (q : ElectronAllocation ι m.electrons) (i j : ι), Opt q → charge q i * charge q j ≤ -1 →
        ∀ r ≥ L, ∀ (Y : Configuration m) (c : ι → Spatial),
          (Y, c) ∈ fixedShapeCentreLayouts m ν Q → c ∈ separatedPairCentreLayouts i j r G →
          JoinedIn {Z | groundEnergy m Z < E} Y W := by
  intro E Opt charge
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_electronAllocation_lt_and_gt_of_ne hIonic₀
  have hNe : a ≠ b := by
    intro h
    subst b
    exact (not_lt_of_ge ha.le) hb
  have hPos : 0 < charge q₀ a := sub_pos.mpr (by exact_mod_cast ha)
  have hNeg : charge q₀ b < 0 := sub_neg.mpr (by exact_mod_cast hb)
  have hAttract : charge q₀ a * charge q₀ b ≤ -1 := by
    have h := mul_neg_of_pos_of_neg hPos hNeg
    have hInt : (((nuclearFragment m ν a).electrons : ℤ) - q₀.val a) *
        (((nuclearFragment m ν b).electrons : ℤ) - q₀.val b) < 0 := by
      dsimp only [charge] at h
      exact_mod_cast h
    have hOne : (((nuclearFragment m ν a).electrons : ℤ) - q₀.val a) *
        (((nuclearFragment m ν b).electrons : ℤ) - q₀.val b) ≤ -1 := by omega
    dsimp only [charge]
    exact_mod_cast hOne
  obtain ⟨G, L, hG, hL, ref, hRef⟩ := exists_common_strictReference_of_optimal_oppositePair_layouts
    m ν hn Q ⟨q₀, hOpt₀, a, b, hAttract⟩
  obtain ⟨δ, T, hδ, hT, hRay⟩ := exists_inducedClosePair_neutral_reference_ray m ν hν Q hNe hNeutral 1 zero_lt_one
  obtain ⟨B, _, hLayout⟩ := exists_labelled_fixedShape_pairRay_layout m ν Q hNe
  let z := max T (max B (max L Rpair))
  let r := z ^ (16 : ℕ)
  have hzT : T ≤ z := le_max_left _ _
  have hzB : B ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hzL : L ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hzR : Rpair ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hz : 1 ≤ z := hT.trans hzT
  have hzr : z ≤ r := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ (16 : ℕ))
  have hr : 0 < r := zero_lt_one.trans_le (hz.trans hzr)
  obtain ⟨e, hDir⟩ := hRay z hzT
  have hNorm : ‖r • e.val‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_of_nonneg hr.le]
  obtain ⟨Y, c, hSep, _, hY⟩ := hLayout (r • e.val) (hNorm.symm ▸ hzB.trans hzr)
  have hDist : dist (c a) (c b) = r := by rw [dist_comm, dist_eq_norm, hSep, hNorm]
  have hPair := (hDir Y c hY hSep).2
  have hStrict : groundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b}) <
      fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
        fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons :=
    hPair.trans_le (sub_le_self _ (div_nonneg hδ.le (by positivity)))
  obtain ⟨W, d, hW, hCore, ha', hb', hDom, hWenergy⟩ :=
    exists_neutralPair_fullLayout_with_spectatorClearance m ν Q hNe hNeutral Y c hY G hStrict
  have hDom' : d ∈ separatedPairCentreLayouts a b r G := hDist ▸ hDom
  have hBridge := hRef q₀ a b hOpt₀ hAttract r (hzL.trans hzr) W d hW hDom'
  refine ⟨G, L, hG, hL, a, b, W, d, hNe, ?_, hW, hWenergy, ?_, ?_⟩
  · rw [ha', hb', hDist]
    exact hzR.trans hzr
  · rw [hCore]
    exact hStrict
  · intro q i j hOpt hOpp s hs U v hU hV
    exact (hRef q i j hOpt hOpp s hs U v hU hV).trans hBridge.symm

end Isomerization
