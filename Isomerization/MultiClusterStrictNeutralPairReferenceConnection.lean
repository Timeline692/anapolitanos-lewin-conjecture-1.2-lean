import Isomerization.MultiClusterNeutralPairReferenceConnection
import Isomerization.SeparatedPairCentrePath

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- All spectator centres are away from the origin and from each other. -/
def AreRemoteSpectatorSites {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (L : ℝ) (c : ι → Spatial) : Prop :=
  (∀ j : NuclearSubsetSpectator A, L ≤ ‖c j.val‖) ∧
    (Pairwise fun j k : NuclearSubsetSpectator A => L ≤ dist (c j.val) (c k.val))

set_option maxHeartbeats 2500000 in
/-- A clearance ratio large enough compared with the first pair centre
also supplies absolute clearance for compact spectator paths. -/
theorem areRemoteSpectatorSites_of_pairClearance
    {ι : Type*} [DecidableEq ι] {a b : ι} {c : ι → Spatial} {r G L : ℝ}
    (hClear : c ∈ separatedPairCentreLayouts a b r G) (hBudget : L + ‖c a‖ ≤ G * r) :
    AreRemoteSpectatorSites ({a, b} : Finset ι) L c := by
  constructor
  · intro k
    have hka : k.val ≠ a := fun h => k.property (by simp [h])
    have hSep := hClear.2 k.val a hka
      (fun h => k.property (Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst h))))
      (fun h => k.property (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.fst h)))))
    have hTriangle := dist_triangle (c k.val) 0 (c a)
    rw [dist_zero_right, dist_zero_left] at hTriangle
    linarith only [hSep, hTriangle, hBudget]
  · intro j k hjk
    have hSep := hClear.2 j.val k.val (fun h => hjk (Subtype.ext h))
      (fun h => j.property (Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst h))))
      (fun h => j.property (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.fst h)))))
    exact (le_add_of_nonneg_right (norm_nonneg (c a))).trans (hBudget.trans hSep)

set_option maxHeartbeats 9500000 in
/-- Two strict pair projections at the same shapes join after sufficiently
remote spectator placement. The reference clearance is fixed before
the choice of a second strict pair projection or a path to it. -/
theorem exists_neutralPair_fixedShape_referenceClearance
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let A : Finset ι := {a, b}
    let M := nuclearSubset m ν A
    let D := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ R : ℝ, ∀ (T : Configuration m) (d : ι → Spatial),
      (T, d) ∈ fixedShapeCentreLayouts m ν Q → R ≤ dist (d a) (d b) →
      groundEnergy M (nuclearSubsetConfiguration m T ν A) < D →
      ∃ LT : ℝ, 0 < LT ∧ ∀ (V : Configuration m) (dv : ι → Spatial),
        (V, dv) ∈ fixedShapeCentreLayouts m ν Q →
        nuclearSubsetConfiguration m V ν A = nuclearSubsetConfiguration m T ν A →
        AreRemoteSpectatorSites A LT dv →
        ∀ (U : Configuration m) (c : ι → Spatial),
          (U, c) ∈ fixedShapeCentreLayouts m ν Q → R ≤ dist (c a) (c b) →
          groundEnergy M (nuclearSubsetConfiguration m U ν A) < D →
          ∃ LU : ℝ, 0 < LU ∧ ∀ (W : Configuration m) (cw : ι → Spatial),
            (W, cw) ∈ fixedShapeCentreLayouts m ν Q →
            nuclearSubsetConfiguration m W ν A = nuclearSubsetConfiguration m U ν A →
            AreRemoteSpectatorSites A LU cw → JoinedIn {Y | groundEnergy m Y < E} W V := by
  intro A M D E
  let J := NuclearSubsetSpectator A
  let Z (j : J) := Q j.val
  let n (j : J) := (nuclearFragment m ν j.val).electrons
  have hCount : M.electrons + ∑ j, n j = m.electrons := by
    change (nuclearSubset m ν {a, b}).electrons + (∑ j : J, (nuclearFragment m ν j.val).electrons) = _
    rw [nuclearSubsetPair_electrons_eq m ν hab]
    exact (sum_pair_and_spectators (fun j => (nuclearFragment m ν j).electrons) hab).trans
      (sum_nuclearFragment_electrons m ν)
  have hE : D + (∑ j : J, fragmentGroundEnergy (nuclearFragment m ν j.val) (Z j) (n j)) = E :=
    (sum_pair_and_spectators
      (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
      hab).trans hOpt
  obtain ⟨R, hCore⟩ := exists_closePair_strict_connection_for_full_layouts_of_neutral_optimal m ν hν Q hab hOpt
  refine ⟨R, fun T d hT hDistT hStrictT => ?_⟩
  let PT := nuclearSubsetConfiguration m T ν A
  have hBelowT : fragmentGroundEnergy M PT M.electrons < D := by
    rwa [fragmentGroundEnergy_neutral]
  obtain ⟨LT, hLT, hMoveT⟩ :=
    exists_nuclearSubsetSpectators_strict_siteConnection m ν A PT Z M.electrons n hCount D hBelowT
  refine ⟨LT, hLT, fun V dv hV hVPair hFarV U c hU hDistU hStrictU => ?_⟩
  let PU := nuclearSubsetConfiguration m U ν A
  have hBelowU : fragmentGroundEnergy M PU M.electrons < D := by
    rwa [fragmentGroundEnergy_neutral]
  obtain ⟨LU, hLU, hMoveU⟩ :=
    exists_nuclearSubsetSpectators_strict_siteConnection m ν A PU Z M.electrons n hCount D hBelowU
  refine ⟨LU, hLU, fun W cw hW hWPair hFarW => ?_⟩
  obtain ⟨p, hp⟩ := hCore U T c d hDistU hDistT hU hT hStrictU hStrictT
  have hp' (t : unitInterval) : fragmentGroundEnergy M (p t) M.electrons < D := by
    rw [fragmentGroundEnergy_neutral]
    exact hp t
  obtain ⟨L, _, hLift⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A p p.continuous Z M.electrons n hCount D hp'
  let B := max L (max LT LU)
  obtain ⟨site, hNorm, hSiteSep⟩ := exists_far_spectator_target_sites (κ := J) (0 : Spatial) 0 B
  have hSiteNorm (j : J) : B ≤ ‖site j‖ := by
    simpa only [dist_zero_right] using (hNorm j).1
  have hBL : L ≤ B := le_max_left _ _
  have hBT : LT ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBU : LU ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨F, hF, hProj, hSpec, hEnergy⟩ :=
    hLift site (fun j => hBL.trans (hSiteNorm j)) (fun _ _ hjk => hBL.trans (hSiteSep hjk))
  obtain ⟨pu, hpu⟩ := hMoveU (fun j => cw j.val) site hFarW.1 hFarW.2
    (fun j => hBU.trans (hSiteNorm j)) (fun _ _ hjk => hBU.trans (hSiteSep hjk))
    W (F 0) hWPair ((hProj 0).trans p.source) (fun j => hW j.val) (hSpec 0)
  obtain ⟨pt, hpt⟩ := hMoveT site (fun j => dv j.val)
    (fun j => hBT.trans (hSiteNorm j)) (fun _ _ hjk => hBT.trans (hSiteSep hjk)) hFarV.1 hFarV.2
    (F 1) V ((hProj 1).trans p.target) hVPair (hSpec 1) (fun j => hV j.val)
  have hMid : JoinedIn {Y | groundEnergy m Y < E} (F 0) (F 1) :=
    ⟨⟨⟨F, hF⟩, rfl, rfl⟩, fun t => (hEnergy t).trans_eq hE⟩
  exact (show JoinedIn {Y | groundEnergy m Y < E} W (F 0) from
    ⟨pu, fun t => (hpu t).2.trans_eq hE⟩).trans
      (hMid.trans ⟨pt, fun t => (hpt t).2.trans_eq hE⟩)

end Isomerization
