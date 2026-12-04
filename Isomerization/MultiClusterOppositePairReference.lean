import Isomerization.MultiClusterPointChargePathLift
import Isomerization.SeparatedPairCentrePath

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- A single integer-strength attractive pair outweighs the remaining
monopole interactions once their separation ratio is sufficiently large. -/
theorem pointChargeEnergy_le_neg_half_of_separatedPairCentreLayout
    {ι : Type*} [Fintype ι] (q : ι → ℝ) {a b : ι} (hab : a ≠ b)
    {d g : ℝ} (hd : 0 < d) (hg : 0 < g) (hAttr : q a * q b ≤ -1)
    (hOthers : (∑ p : ι × ι, |q p.1 * q p.2|) ≤ g)
    {c : ι → Spatial} (hc : c ∈ separatedPairCentreLayouts a b d g) :
    pointChargeEnergy q c ≤ -(1 / 2) / d := by
  have hEnergy := pointChargeEnergy_le_pair_add_bound q c hab (mul_pos hg hd) hc.2
  rw [hc.1, ← Finset.sum_div] at hEnergy
  have hBudget : (∑ p : ι × ι, |q p.1 * q p.2|) / (g * d) ≤ 1 / d := calc
    _ ≤ g / (g * d) := div_le_div_of_nonneg_right hOthers (by positivity)
    _ = _ := by field_simp [hg.ne', hd.ne']
  have hClose := div_le_div_of_nonneg_right hAttr hd.le
  linarith only [hEnergy, hBudget, hClose,
    show -(1 / 2 : ℝ) / d = (-1) / d + (1 / d) / 2 by ring]

/-- The close pair is the least separated pair when the other distances
have separation ratio at least one. -/
theorem separatedPairCentreLayouts_pairwise {ι : Type*} {a b : ι} {d g : ℝ} (hd : 0 ≤ d) (hg : 1 ≤ g)
    {c : ι → Spatial} (hc : c ∈ separatedPairCentreLayouts a b d g) :
    Pairwise fun i j => d ≤ dist (c i) (c j) := by
  intro i j hij
  by_cases h₁ : (i, j) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    exact hc.1.ge
  by_cases h₂ : (i, j) = (b, a)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    rw [dist_comm]
    exact hc.1.ge
  exact (le_mul_of_one_le_left hd hg).trans (hc.2 i j hij h₁ h₂)

/-- A path of centres lifts whenever the prescribed fixed shapes have
strict energy bounds at all of its layouts. -/
theorem joinedIn_fixedShapeLayout_of_centrePath
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (S : Set (ι → Spatial)) (E : ℝ),
      (∀ c ∈ S, Pairwise fun i j => L ≤ dist (c i) (c j)) →
      (∀ c ∈ S, ∀ Y : Configuration m, (Y, c) ∈ fixedShapeCentreLayouts m ν Q → groundEnergy m Y < E) →
      ∀ {x y} (Y W : Configuration m), JoinedIn S x y →
      (Y, x) ∈ fixedShapeCentreLayouts m ν Q → (W, y) ∈ fixedShapeCentreLayouts m ν Q →
      JoinedIn {Z | groundEnergy m Z < E} Y W := by
  obtain ⟨L, hL, F, hF, hLayout, hUnique⟩ := exists_continuous_labelled_fixedShape_centreLayout m ν Q
  refine ⟨L, hL, fun S E hSep hEnergy x y Y W hPath hY hW => ?_⟩
  obtain ⟨p, hp⟩ := hPath
  let C (t : unitInterval) : {c : ι → Spatial // Pairwise fun i j => L ≤ dist (c i) (c j)} :=
    ⟨p t, hSep (p t) (hp t)⟩
  have hC : Continuous C := p.continuous.subtype_mk _
  have hSource : F (C 0) = Y := hUnique (C 0) Y (by simpa only [C, p.source] using hY)
  have hTarget : F (C 1) = W := hUnique (C 1) W (by simpa only [C, p.target] using hW)
  exact ⟨⟨⟨F ∘ C, hF.comp hC⟩, hSource, hTarget⟩, fun t => hEnergy (p t) (hp t) _ (hLayout (C t))⟩

set_option maxHeartbeats 4200000 in
/-- Every sufficiently remote layout dominated by the same attractive
pair reaches a fixed molecular reference. First change the labelled
centres at the entrance pair distance, then change the length along
the fixed unit layout. Both parts lie in the actual strict sublevel. -/
theorem exists_fixedShape_oppositePair_reference_of_scaled_upper
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (q : ι → ℝ) (E : ℝ)
    {a b : ι} (hab : a ≠ b) (hAttr : q a * q b ≤ -1)
    (r₀ : ℝ) (err : ℝ → ℝ) (hErr : Tendsto (fun r => r * err r) atTop (𝓝 0))
    (hUpper : ∀ r ≥ r₀, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun i j => r ≤ dist (c i) (c j)) →
      groundEnergy m Y ≤ E + pointChargeEnergy q c + err r) :
    ∃ g R : ℝ, 1 ≤ g ∧ (∑ p : ι × ι, |q p.1 * q p.2|) ≤ g ∧ 1 ≤ R ∧ ∃ ref : ι → Spatial,
      ref ∈ separatedPairCentreLayouts a b 1 (g + 1) ∧
      ∀ d ≥ R, ∀ scale ≥ R, ∀ (Y W : Configuration m) (c : ι → Spatial),
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
        c ∈ separatedPairCentreLayouts a b d (g + 1) →
        (W, scale • ref) ∈ fixedShapeCentreLayouts m ν Q →
        JoinedIn {Z | groundEnergy m Z < E} Y W := by
  obtain ⟨L, _, hLift⟩ := joinedIn_fixedShapeLayout_of_centrePath m ν Q
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((tendsto_order.mp hErr).2 _ (by norm_num : (0 : ℝ) < 1 / 2))
  let R := max 1 (max r₀ (max L T))
  let g := 1 + ∑ p : ι × ι, |q p.1 * q p.2|
  have hg : 1 ≤ g := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hOthers : (∑ p : ι × ι, |q p.1 * q p.2|) ≤ g := le_add_of_nonneg_left zero_le_one
  have hR : 1 ≤ R := le_max_left _ _
  have hRL : L ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRT : T ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR₀ : r₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨ref, hRef⟩ := exists_unit_separatedPairCentreLayout hab (g + 1)
  refine ⟨g, R, hg, hOthers, hR, ref, hRef, fun d hd scale hScale Y W c hY hC hW => ?_⟩
  let S := {w : ι → Spatial | ∃ r ≥ R, w ∈ separatedPairCentreLayouts a b r g}
  have hS (w : ι → Spatial) (hw : w ∈ S) : Pairwise fun i j => L ≤ dist (w i) (w j) := by
    obtain ⟨r, hr, hSep⟩ := hw
    exact fun _ _ hij => (hRL.trans hr).trans
      (separatedPairCentreLayouts_pairwise (zero_le_one.trans (hR.trans hr)) hg hSep hij)
  have hEnergy (w : ι → Spatial) (hw : w ∈ S) (U : Configuration m)
      (hU : (U, w) ∈ fixedShapeCentreLayouts m ν Q) : groundEnergy m U < E := by
    obtain ⟨r, hr, hSep⟩ := hw
    have hPosR : 0 < r := zero_lt_one.trans_le (hR.trans hr)
    have hV := pointChargeEnergy_le_neg_half_of_separatedPairCentreLayout q hab hPosR
      (zero_lt_one.trans_le hg) hAttr hOthers hSep
    have hb := hUpper r (hR₀.trans hr) U w hU (separatedPairCentreLayouts_pairwise hPosR.le hg hSep)
    have he : err r < (1 / 2) / r := (lt_div_iff₀ hPosR).2 (by simpa only [mul_comm] using hT r (hRT.trans hr))
    rw [neg_div] at hV
    linarith only [hV, hb, he]
  have hPosD : 0 < d := zero_lt_one.trans_le (hR.trans hd)
  have hMid : d • ref ∈ separatedPairCentreLayouts a b d (g + 1) := by
    simpa only [mul_one] using smul_mem_separatedPairCentreLayouts hPosD.le hRef
  have hPath₁ : JoinedIn S c (d • ref) :=
    (joinedIn_separatedPairCentreLayouts hab hPosD (zero_le_one.trans hg) hC hMid).mono
      (fun _ hw => ⟨d, hd, hw⟩)
  have hRef' : ref ∈ separatedPairCentreLayouts a b 1 g := by
    refine ⟨hRef.1, fun i j hij h₁ h₂ => ?_⟩
    have h := hRef.2 i j hij h₁ h₂
    linarith only [h]
  have hLine := ((convex_Ici R).isPathConnected ⟨R, mem_Ici.mpr le_rfl⟩).joinedIn
    d (mem_Ici.mpr hd) scale (mem_Ici.mpr hScale)
  have hCont : Continuous (fun s : ℝ => s • ref) := continuous_id.smul continuous_const
  have hPath₂ : JoinedIn S (d • ref) (scale • ref) := (hLine.map hCont).mono (by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    simpa only [mul_one] using smul_mem_separatedPairCentreLayouts (zero_le_one.trans (hR.trans hr)) hRef')
  exact hLift S E hS hEnergy Y W (hPath₁.trans hPath₂) hY hW

end Isomerization
