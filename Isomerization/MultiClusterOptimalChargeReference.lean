import Isomerization.MultiClusterOppositePairReference
import Isomerization.MultiClusterSignedOccupationUpper
import Isomerization.NeutralPointChargeSectorConnectivity

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The actual molecular energy has a uniform signed upper bound with
vanishing scaled error for every minimizing occupation at fixed shapes. -/
theorem exists_optimalAllocation_scaled_pointCharge_upper_on_fixedShape
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (hn : 0 < m.electrons) (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ r₀ : ℝ, ∃ err : ℝ → ℝ, Tendsto (fun r => r * err r) atTop (𝓝 0) ∧
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
        fragmentThreshold (nuclearFragment m ν) Q m.electrons →
      let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
      ∀ r ≥ r₀, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun i j => r ≤ dist (c i) (c j)) →
      groundEnergy m Y ≤ fragmentThreshold (nuclearFragment m ν) Q m.electrons +
        pointChargeEnergy charge c + err r := by
  obtain ⟨a, C, δ, r₀, ha, _, hδ, _, hBound⟩ :=
    uniform_fragmentGroundEnergy_le_pointChargeEnergy_sqrt_on_compact m ν hn le_rfl
      (isCompact_singleton (x := Q)) ⟨Q, mem_singleton Q⟩
  let D := 8 * ((m.electrons : ℝ) + m.electrons) ^ (2 : ℕ)
  let err (r : ℝ) := C * Real.exp (-a * Real.sqrt r) + D * Real.sqrt r / r ^ (2 : ℕ)
  refine ⟨r₀, err, tendsto_scaled_sqrtSupport_monopoleError ha C D, ?_⟩
  intro q hOpt charge r hr Y c hY hSep
  have h := hBound r hr Q (mem_singleton Q) Y c hY hSep q
    (hOpt.trans_le (le_add_of_nonneg_right hδ.le))
  dsimp only at h
  rw [fragmentGroundEnergy_neutral, hOpt] at h
  exact h

private theorem exists_labelled_fixedShape_layout_on_dilations {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (x : ι → Spatial) (hx : Function.Injective x) :
    ∃ R : ℝ, 0 < R ∧ ∀ s ≥ R, ∃ Y : Configuration m, (Y, s • x) ∈ fixedShapeCentreLayouts m ν Q := by
  obtain ⟨L, _, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  obtain ⟨d, hd, hSep⟩ := exists_uniform_path_layout_separation (Path.refl x) (fun _ => hx)
  refine ⟨max 1 (L / d), zero_lt_one.trans_le (le_max_left _ _), fun s hs => hLayout _ ?_⟩
  have hs₀ : 0 ≤ s := zero_le_one.trans ((le_max_left _ _).trans hs)
  have hsL : L ≤ s * d := (div_le_iff₀ hd).1 ((le_max_right _ _).trans hs)
  intro i j hij
  change L ≤ dist (s • x i) (s • x j)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs₀, ← dist_eq_norm]
  exact hsL.trans (mul_le_mul_of_nonneg_left (hSep 0 hij) hs₀)

set_option maxHeartbeats 4800000 in
/-- A finite collection of charged occupation references shares a
single physical reference at every sufficiently large common scale.
The connection uses the intersection of the actual negative sectors. -/
theorem exists_common_fixedShape_reference_of_optimal_chargeSectors
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (q : κ → ElectronAllocation ι m.electrons)
    (hOpt : ∀ k, (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) ((q k).val j)) =
        fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (ref : κ → ι → Spatial) :
    let charge (k : κ) (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (q k).val j
    (∀ k, charge k ≠ 0) →
    (∀ k, ref k ∈ negativePointChargeSector (charge k)) →
    ∃ R : ℝ, 0 < R ∧ ∀ scale ≥ R, ∃ W : Configuration m,
      ∀ k (Y : Configuration m), (Y, scale • ref k) ∈ fixedShapeCentreLayouts m ν Q →
        JoinedIn {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons} Y W := by
  intro charge hNonzero hRef
  classical
  let k₀ := Classical.arbitrary κ
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  obtain ⟨r₀, err, hErr, hUpper⟩ := exists_optimalAllocation_scaled_pointCharge_upper_on_fixedShape m ν hn Q
  have hArc (k : κ) {x y : ι → Spatial} (hp : JoinedIn (negativePointChargeSector (charge k)) x y) :=
    exists_fixedShape_connection_of_pointChargePath_and_scaled_upper m ν Q (charge k) E hp r₀ err hErr
      (hUpper (q k) (hOpt k))
  obtain ⟨R₀, hR₀, hBase⟩ := exists_labelled_fixedShape_layout_on_dilations m ν Q (ref k₀) (hRef k₀).1
  have hNeutral (k : κ) : ∑ j, charge k j = 0 := sum_occupation_pointCharges_eq_zero m ν (q k)
  have hConn (k : κ) : IsPathConnected (negativePointChargeSector (charge k)) :=
    isPathConnected_negativePointChargeSector (charge k) (hNeutral k) (hNonzero k)
  have hLocal (k : κ) : ∃ R : ℝ, 0 < R ∧ ∀ scale ≥ R, ∀ Y W : Configuration m,
      (Y, scale • ref k) ∈ fixedShapeCentreLayouts m ν Q →
      (W, scale • ref k₀) ∈ fixedShapeCentreLayouts m ν Q →
      JoinedIn {Z | groundEnergy m Z < E} Y W := by
    obtain ⟨x, hx, hx₀⟩ := negativePointChargeSector_inter_nonempty (charge k) (charge k₀)
      (hNeutral k) (hNeutral k₀) (hNonzero k) (hNonzero k₀)
    obtain ⟨A, hA, hPathA⟩ := hArc k ((hConn k).joinedIn _ (hRef k) _ hx)
    obtain ⟨B, _, hPathB⟩ := hArc k₀ ((hConn k₀).joinedIn _ hx₀ _ (hRef k₀))
    obtain ⟨D, _, hD⟩ := exists_labelled_fixedShape_layout_on_dilations m ν Q x hx.1
    let R := max A (max B D)
    refine ⟨R, hA.trans_le (le_max_left _ _), fun scale hs Y W hY hW => ?_⟩
    obtain ⟨U, hU⟩ := hD scale ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
    exact (hPathA scale ((le_max_left _ _).trans hs) Y U hY hU).trans
      (hPathB scale ((le_max_left _ _).trans ((le_max_right _ _).trans hs)) U W hU hW)
  choose R hR hConnect using hLocal
  refine ⟨max R₀ (∑ k, R k), hR₀.trans_le (le_max_left _ _), fun scale hs => ?_⟩
  obtain ⟨W, hW⟩ := hBase scale ((le_max_left _ _).trans hs)
  refine ⟨W, fun k Y hY => hConnect k scale ?_ Y W hY hW⟩
  exact (Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ k)).trans
    ((le_max_right _ _).trans hs)

end Isomerization
