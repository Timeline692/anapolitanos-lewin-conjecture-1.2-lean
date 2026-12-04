import Isomerization.MultiClusterOptimalChargeReference

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 5000000 in
/-- The same fixed physical reference works for every optimal charged
occupation and every dominant attractive pair. -/
theorem exists_common_strictReference_of_optimal_oppositePair_layouts
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let Opt (q : ElectronAllocation ι m.electrons) : Prop :=
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E
    let charge (q : ElectronAllocation ι m.electrons) (j : ι) : ℝ :=
      ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    (∃ q, Opt q ∧ ∃ a b, charge q a * charge q b ≤ -1) →
    ∃ G L : ℝ, 1 ≤ G ∧ 1 ≤ L ∧ ∃ W : Configuration m,
      ∀ (q : ElectronAllocation ι m.electrons) (a b : ι), Opt q → charge q a * charge q b ≤ -1 →
      ∀ d ≥ L, ∀ (Y : Configuration m) (c : ι → Spatial),
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q → c ∈ separatedPairCentreLayouts a b d G →
        JoinedIn {Z | groundEnergy m Z < E} Y W := by
  intro E Opt charge hExists
  classical
  let K := {p : ElectronAllocation ι m.electrons × (ι × ι) //
    Opt p.1 ∧ charge p.1 p.2.1 * charge p.1 p.2.2 ≤ -1}
  letI : Fintype K := Fintype.ofFinite K
  haveI : Nonempty K := by
    obtain ⟨q, hq, a, b, hab⟩ := hExists
    exact ⟨⟨(q, a, b), hq, hab⟩⟩
  let alloc (k : K) := k.val.1
  let left (k : K) := k.val.2.1
  let right (k : K) := k.val.2.2
  have hAttr (k : K) : charge (alloc k) (left k) * charge (alloc k) (right k) ≤ -1 := k.property.2
  have hNe (k : K) : left k ≠ right k := by
    intro h
    have hBad := hAttr k
    rw [h] at hBad
    linarith only [hBad, mul_self_nonneg (charge (alloc k) (right k))]
  have hNonzero (k : K) : charge (alloc k) ≠ 0 := by
    intro h
    have hBad := hAttr k
    rw [h] at hBad
    norm_num at hBad
  obtain ⟨r₀, err, hErr, hUpper⟩ := exists_optimalAllocation_scaled_pointCharge_upper_on_fixedShape m ν hn Q
  have hRefExists (k : K) := exists_fixedShape_oppositePair_reference_of_scaled_upper
    m ν Q (charge (alloc k)) E (hNe k) (hAttr k) r₀ err hErr (hUpper (alloc k) k.property.1)
  choose g R hg hSum hR ref hRef hJoin using hRefExists
  have hRefG (k : K) : ref k ∈ separatedPairCentreLayouts (left k) (right k) 1 (g k) := by
    refine ⟨(hRef k).1, fun i j hij h₁ h₂ => ?_⟩
    have h := (hRef k).2 i j hij h₁ h₂
    linarith only [h]
  have hRefSep (k : K) : Pairwise fun i j => 1 ≤ dist (ref k i) (ref k j) :=
    separatedPairCentreLayouts_pairwise zero_le_one (hg k) (hRefG k)
  have hRefNeg (k : K) : ref k ∈ negativePointChargeSector (charge (alloc k)) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_contra h
      have hs := hRefSep k h
      change 1 ≤ dist (ref k i) (ref k j) at hs
      rw [hij, dist_self] at hs
      norm_num at hs
    · have h := pointChargeEnergy_le_neg_half_of_separatedPairCentreLayout (charge (alloc k)) (hNe k)
        zero_lt_one (zero_lt_one.trans_le (hg k)) (hAttr k) (hSum k) (hRefG k)
      exact h.trans_lt (by norm_num)
  obtain ⟨S, _, hCommon⟩ := exists_common_fixedShape_reference_of_optimal_chargeSectors
    m ν hn Q alloc (fun k => k.property.1) ref hNonzero hRefNeg
  obtain ⟨B, _, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  let G := 1 + ∑ k, (g k + 1)
  let L := max 1 (∑ k, R k)
  let scale := max L (max B S)
  have hG : 1 ≤ G := le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => by linarith only [hg k])
  have hL : 1 ≤ L := le_max_left _ _
  have hLs : L ≤ scale := le_max_left _ _
  have hRbound (k : K) : R k ≤ L :=
    (Finset.single_le_sum (fun j _ => zero_le_one.trans (hR j)) (Finset.mem_univ k)).trans (le_max_right _ _)
  have hGbound (k : K) : g k + 1 ≤ G :=
    (Finset.single_le_sum (f := fun j => g j + 1) (fun j _ => by linarith only [hg j]) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨W, hW⟩ := hCommon scale ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨G, L, hG, hL, W, fun q a b hOpt hOpp d hd Y c hY hC => ?_⟩
  let k : K := ⟨(q, a, b), hOpt, hOpp⟩
  have hScalePos : 0 ≤ scale := zero_le_one.trans (hL.trans hLs)
  have hRefScale : scale • ref k ∈ separatedPairCentreLayouts (left k) (right k) scale (g k) := by
    simpa only [mul_one] using smul_mem_separatedPairCentreLayouts hScalePos (hRefG k)
  obtain ⟨U, hU⟩ := hLayout (scale • ref k) (fun _ _ hij =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (separatedPairCentreLayouts_pairwise hScalePos (hg k) hRefScale hij))
  have hC' : c ∈ separatedPairCentreLayouts (left k) (right k) d (g k + 1) := by
    exact ⟨hC.1, fun i j hij h₁ h₂ => (mul_le_mul_of_nonneg_right (hGbound k)
      (zero_le_one.trans (hL.trans hd))).trans (hC.2 i j hij h₁ h₂)⟩
  exact (hJoin k d ((hRbound k).trans hd) scale ((hRbound k).trans hLs) Y U c hY hC' hU).trans (hW k U hU)

end Isomerization
