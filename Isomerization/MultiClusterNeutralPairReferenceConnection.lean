import Isomerization.MultiClusterBoundSubsetSpectatorMotion
import Isomerization.MultiClusterSameNeutralPairConnection

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- A buffered neutral contact joins any sufficiently remote physical
reference with the specified strict isolated pair. The reference's
spectators need no buffered occupation trial. -/
theorem exists_joinedIn_bufferedNeutral_to_strictPairReference
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {γ : ℝ} (hγ : 0 < γ) :
    let A : Finset ι := {a, b}
    let M := nuclearSubset m ν A
    let D := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ S : ℝ, 4 ≤ S ∧ ∀ (T : Configuration m) (d : ι → Spatial),
      (T, d) ∈ fixedShapeCentreLayouts m ν Q → S ≤ dist (d a) (d b) →
      groundEnergy M (nuclearSubsetConfiguration m T ν A) < D →
      ∃ L : ℝ, 0 < L ∧ ∀ cRef : NuclearSubsetSpectator A → Spatial,
        (∀ j, L ≤ ‖cRef j‖) → (Pairwise fun i j => L ≤ dist (cRef i) (cRef j)) →
        ∀ YRef : Configuration m, nuclearSubsetConfiguration m YRef ν A = nuclearSubsetConfiguration m T ν A →
        (∀ j : NuclearSubsetSpectator A, nuclearFragmentConfiguration m YRef ν j.val =
          translate (nuclearFragment m ν j.val) (cRef j) (Q j.val)) →
        ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
          IsBufferedNeutralPairContact m ν Q a b γ s Y c →
          JoinedIn {W | groundEnergy m W < E} Y YRef := by
  intro A M D E
  let J := NuclearSubsetSpectator A
  let Z (j : J) := Q j.val
  let ns (j : J) := (nuclearFragment m ν j.val).electrons
  have hTotal : M.electrons + ∑ j, ns j = m.electrons := by
    change (nuclearSubset m ν {a, b}).electrons + (∑ j : J, (nuclearFragment m ν j.val).electrons) = _
    rw [nuclearSubsetPair_electrons_eq m ν hab]
    exact (sum_pair_and_spectators (fun j => (nuclearFragment m ν j).electrons) hab).trans
      (sum_nuclearFragment_electrons m ν)
  have hD : D + (∑ j : J, fragmentGroundEnergy (nuclearFragment m ν j.val) (Z j) (ns j)) = E :=
    (sum_pair_and_spectators
      (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
      hab).trans hOpt
  obtain ⟨L₀, hCoreJoin⟩ :=
    exists_closePair_strict_connection_for_full_layouts_of_neutral_optimal m ν hν Q hab hOpt
  obtain ⟨B₀, hB₀, hPair⟩ := uniform_neutral_powerContact_isolatedPair_below_threshold m ν Q hγ
  obtain ⟨B₁, _, hPark⟩ := uniform_parkedNeutralContact_below_threshold m ν Q hγ
  let S := max (2 * L₀) (max B₀ B₁)
  have hB₀S : B₀ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hB₁S : B₁ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS : 4 ≤ S := hB₀.trans hB₀S
  refine ⟨S, hS, fun T d hT hFarT hStrictT => ?_⟩
  let P := nuclearSubsetConfiguration m T ν A
  have hStrictP : fragmentGroundEnergy M P M.electrons < D := by
    rw [fragmentGroundEnergy_neutral]
    exact hStrictT
  obtain ⟨LRef, hLRef, hMoveRef⟩ :=
    exists_nuclearSubsetSpectators_strict_siteConnection m ν A P Z M.electrons ns hTotal D hStrictP
  refine ⟨LRef, hLRef, fun cRef hNormRef hSepRef YRef hPairRef hShapeRef s hs Y c h => ?_⟩
  have hsPos : 0 < s := (by norm_num : (0 : ℝ) < 4).trans_le (hS.trans hs)
  obtain ⟨q, hNeutral, u, hm, he⟩ := h.trial
  have hq : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E := by
    have hCount (j : ι) : q.val j = (nuclearFragment m ν j).electrons := by
      have hj := (sub_eq_zero.mp (hNeutral j)).symm
      exact_mod_cast hj
    simpa only [hCount] using hOpt
  have hIso := hPair s (hB₀S.trans hs) Y c h.shape a b hab h.pairUpper h.otherFar
    h.nuclearRadius q hNeutral hq u.val u.property hm he
  have hStrictY : groundEnergy M (nuclearSubsetConfiguration m Y ν A) < D :=
    hIso.trans_le ((sub_le_self _ (by positivity)).trans_eq
      (neutral_pair_threshold_eq_fixedShape m ν Q hab hOpt Y c h.shape))
  have hStart : L₀ ≤ dist (c a) (c b) := by
    have hScale := (le_max_left (2 * L₀) _).trans hs
    exact (by linarith only [hScale] : L₀ ≤ s / 2).trans (h.separated hab)
  have hEnd : L₀ ≤ dist (d a) (d b) := by
    have hScale : 2 * L₀ ≤ S := le_max_left _ _
    linarith only [hScale, hFarT, hS]
  obtain ⟨p, hp⟩ := hCoreJoin Y T c d hStart hEnd h.shape hT hStrictY hStrictT
  have hBelow (t : unitInterval) : fragmentGroundEnergy M (p t) M.electrons < D := by
    rw [fragmentGroundEnergy_neutral]
    exact hp t
  obtain ⟨LPath, _, hLift⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A p p.continuous Z M.electrons ns hTotal D hBelow
  let H := s ^ (24 : ℕ) / 16
  let R := max (3 * H) (max LPath LRef)
  have hHR : 3 * H ≤ R := le_max_left _ _
  have hLR : LPath ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRR : LRef ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  obtain ⟨sites, hSite, hSep⟩ := exists_far_spectator_target_sites
    (κ := SpectatorOutsidePairIndex a b) (c a) 0 R
  obtain ⟨X, hX, _, _, hXPair, _, hToX, _, _⟩ := hPark s (hB₁S.trans hs) Y c h.shape a b hab h.pairUpper
    h.separated h.otherFar h.nuclearRadius q hNeutral hq u hm he sites
    (fun k => hHR.trans (hSite k).1)
    (fun _ _ hij => (by linarith only [hH] : 2 * H ≤ 3 * H).trans (hHR.trans (hSep hij)))
  let idx (j : J) : SpectatorOutsidePairIndex a b :=
    ⟨j.val, fun h => j.property (by simp [A, h]), fun h => j.property (by simp [A, h])⟩
  let cNew (j : J) := sites (idx j)
  have hNewNorm (j : J) : R ≤ ‖cNew j‖ := by
    simpa only [cNew, dist_zero_right] using (hSite (idx j)).2
  have hNewSep : Pairwise fun i j : J => R ≤ dist (cNew i) (cNew j) := by
    intro i j hij
    have hne : idx i ≠ idx j := fun hEq =>
      hij (Subtype.ext (congrArg (fun k : SpectatorOutsidePairIndex a b => k.val) hEq))
    exact hSep hne
  obtain ⟨F, hF, hPairF, hSpecF, hEnergyF⟩ :=
    hLift cNew (fun j => hLR.trans (hNewNorm j)) (fun _ _ hij => hLR.trans (hNewSep hij))
  have hSpecX (j : J) : nuclearFragmentConfiguration m X ν j.val =
      translate (nuclearFragment m ν j.val) (cNew j) (Z j) := by
    have hPlaced := hX j.val
    change nuclearFragmentConfiguration m X ν j.val =
      translate (nuclearFragment m ν j.val) (spectatorCentreLayout c a b sites j.val) (Q j.val) at hPlaced
    rw [show spectatorCentreLayout c a b sites j.val = cNew j from
      spectatorCentreLayout_spectator c a b sites (idx j)] at hPlaced
    exact hPlaced
  have hXF : F 0 = X := configuration_eq_of_nuclearSubsetSpectator_projections m ν A
    (((hPairF 0).trans p.source).trans hXPair.symm) (fun j => (hSpecF 0 j).trans (hSpecX j).symm)
  have hMiddle : JoinedIn {W | groundEnergy m W < E} X (F 1) :=
    ⟨⟨⟨F, hF⟩, hXF, rfl⟩, fun t => (hEnergyF t).trans_eq hD⟩
  obtain ⟨pRef, hpRef⟩ := hMoveRef cNew cRef
    (fun j => hRR.trans (hNewNorm j)) (fun _ _ hij => hRR.trans (hNewSep hij))
    hNormRef hSepRef (F 1) YRef ((hPairF 1).trans p.target) hPairRef (hSpecF 1) hShapeRef
  exact hToX.trans (hMiddle.trans ⟨pRef, fun t => (hpRef t).2.trans_eq hD⟩)

end Isomerization
