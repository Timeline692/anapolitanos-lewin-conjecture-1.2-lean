import Isomerization.ClosePairCompactShapes
import Isomerization.ClosePairSpectatorRadialDeparture
import Isomerization.ClusterOccupationUpper
import Isomerization.MultiClusterContactPlacement
import Isomerization.NeutralClusterAssignment
import Isomerization.OccupationGroundEnergySelection

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxRecDepth 9000 in
set_option maxHeartbeats 9000000 in
/-- The neutral tenth-radius Dirichlet margin of the new pair gives a
supported trial and allows the old companion to depart at the exact contact
layout, with the new pair fixed along a true strict molecular path. -/
theorem exists_neutralPostContact_pair_departure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := nuclearSubset m ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    let D := fragmentGroundEnergy (nuclearFragment m ν i) (Q i) (nuclearFragment m ν i).electrons +
      fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ z₀ : ℝ, 8 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ (Y : Configuration m) (d : ι → Spatial),
      (Y, d) ∈ fixedShapeCentreLayouts m ν Q →
      dist (d i) (d j) = z → dist (d k) (d i) = z ^ (16 : ℕ) →
      (∀ l, dist (Y.val l) (d (ν l)) ≤ z / 32) →
      closedDirichletGroundEnergy M (nuclearSubsetConfiguration m Y ν {i, j})
        (clusterOccupationSector (z / 10) (d ∘ closePairFragmentLabel i j)
          (neutralFragmentAllocation M σ)) ≤ D - 2 * δ / z ^ (6 : ℕ) →
      groundEnergy M (nuclearSubsetConfiguration m Y ν {i, j}) < D - δ / z ^ (6 : ℕ) ∧
      ∀ L : ℝ, ∃ (w : Spatial) (W : Configuration m),
        let c := ionicMovedCentres d k (w - d k)
        L ≤ ‖w‖ ∧ L ≤ dist w (d i) ∧ L ≤ dist w (d j) ∧
        (W, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c i = d i ∧ c j = d j ∧ c k = w ∧
        nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
        (∀ l, W.val l = Y.val l + if ν l = k then w - d k else 0) ∧
        JoinedIn {X | groundEnergy m X < E} Y W := by
  intro M σ D E
  let n (a : ι) := (nuclearFragment m ν a).electrons
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (n a)
  have hUniv : ({i, j, k} : Finset ι) = Finset.univ := by
    ext a
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true] using hCover a
  have hSum {G : Type} [AddCommMonoid G] (f : ι → G) : (∑ a, f a) = f i + f j + f k := by
    rw [← hUniv, Finset.sum_insert (show i ∉ ({j, k} : Finset ι) by simp [hij, hik]),
      Finset.sum_pair hjk, add_assoc]
  have hCount : M.electrons + n k = m.electrons := by
    change (nuclearSubset m ν {i, j}).electrons + n k = m.electrons
    rw [nuclearSubsetPair_electrons_eq m ν hij]
    exact (hSum n).symm.trans (sum_nuclearFragment_electrons m ν)
  have hLevel : D + F k = E := (hSum F).symm.trans hOpt
  obtain ⟨l, hl⟩ := hν k
  have hNucK : 0 < (nuclearFragment m ν k).nuclei :=
    Finset.card_pos.mpr ⟨l, (mem_nuclearFragmentIndices m ν k l).mpr hl⟩
  have hnK : 0 < n k := nuclearFragment_electrons_pos_of_nuclei_pos m ν k hNucK
  obtain ⟨Z₀, hZ₀, hGo⟩ := exists_closePairSpectator_radial_departure_of_sixteenth_power
    m ν hik hjk hCover hCount hnK (show n k ≤ (nuclearFragment m ν k).electrons from le_rfl) (Q k) hδ
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hij
  let Z := closePairShapeRestriction m ν i j ρ Q
  obtain ⟨B, b, _, _, hOcc⟩ := closedDirichletGroundEnergy_le_clusterOccupation_on_compact
    M σ M.electrons (K := {Z}) isCompact_singleton zero_lt_one
  let z₀ := max Z₀ (max (2 * B + b) (10 * B + 1))
  refine ⟨z₀, hZ₀.trans (le_max_left _ _), fun z hz Y d hShape hDist hOld hNuc hDir => ?_⟩
  have hzPos : 0 < z := (by norm_num : (0 : ℝ) < 8).trans_le
    ((hZ₀.trans (le_max_left _ _)).trans hz)
  let P := nuclearSubsetConfiguration m Y ν {i, j}
  let c := d ∘ closePairFragmentLabel i j
  let q := neutralFragmentAllocation M σ
  let A := clusterOccupationSector (z / 10) c q
  have hShapeP (u : Bool) : nuclearFragmentConfiguration M P σ u =
      translate (nuclearFragment M σ u) (c u) (Z u) :=
    closePairShapeRestriction_layout m ν i j ρ hρ Q Y d hShape u
  have hSepBase : 2 * B + b ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hz)
  have hSep : Pairwise fun u v : Bool => 2 * B + b ≤ dist (c u) (c v) := by
    intro u v huv
    cases u <;> cases v
    · exact (huv rfl).elim
    · change 2 * B + b ≤ dist (d i) (d j)
      rw [hDist]
      exact hSepBase
    · change 2 * B + b ≤ dist (d j) (d i)
      rw [dist_comm (d j) (d i), hDist]
      exact hSepBase
    · exact (huv rfl).elim
  have hBR : B < z / 10 := by
    have h := (le_max_right (2 * B + b) (10 * B + 1)).trans ((le_max_right Z₀ _).trans hz)
    linarith only [h]
  have hActive : (dirichletTrialEnergies M P A).Nonempty :=
    (hOcc Z (mem_singleton _) P c hShapeP hSep (z / 10) hBR q).1
  have hCut : closedDirichletGroundEnergy M P A < D - δ / z ^ (6 : ℕ) := by
    have hMargin : 0 < δ / z ^ (6 : ℕ) := by positivity
    have h := hDir
    rw [mul_div_assoc] at h
    exact h.trans_lt (by linarith only [hMargin])
  obtain ⟨ψ, hψ, hSupport, hψE⟩ :=
    exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt M P A hActive hCut
  have hIso := (fragmentGroundEnergy_le_trial M P hψ).trans_lt hψE
  rw [fragmentGroundEnergy_neutral] at hIso
  refine ⟨hIso, fun L => ?_⟩
  have hPairNuc (l : Fin M.nuclei) : dist (P.val l) (d i) ≤ 2 * z := by
    let r := nuclearSubsetEmbedding m ν ({i, j} : Finset ι) l
    have hm : ν r ∈ ({i, j} : Finset ι) := nuclearSubsetEmbedding_mem m ν _ l
    have hOldNuc := hNuc r
    change dist (Y.val r) (d i) ≤ 2 * z
    rcases Finset.mem_insert.mp hm with hri | hrj
    · rw [hri] at hOldNuc
      linarith only [hOldNuc, hzPos]
    · have hrj' := Finset.mem_singleton.mp hrj
      rw [hrj'] at hOldNuc
      have hTri := dist_triangle (Y.val r) (d j) (d i)
      rw [dist_comm (d j) (d i), hDist] at hTri
      linarith only [hOldNuc, hTri, hzPos]
  have hψA (s x) (hx : ψ s x ≠ 0) (l : Fin M.electrons) : dist (x l) (d i) ≤ 2 * z := by
    obtain ⟨η, _, hη⟩ := (mem_clusterOccupationSector (z / 10) c q x).mp (hSupport s x hx)
    have h := hη l
    change dist (x l) (c (η l)) < z / 10 at h
    cases he : η l
    · rw [he] at h
      change dist (x l) (d i) < z / 10 at h
      linarith only [h, hzPos]
    · rw [he] at h
      change dist (x l) (d j) < z / 10 at h
      have hTri := dist_triangle (x l) (d j) (d i)
      rw [dist_comm (d j) (d i), hDist] at hTri
      linarith only [h, hTri, hzPos]
  have hFar : z ^ (16 : ℕ) ≤ dist (d i) (d k) := by
    rw [dist_comm (d i) (d k), hOld]
  obtain ⟨w, W, hNorm, hAway, hPath, hProj, _, hMove⟩ :=
    hGo z ((le_max_left _ _).trans hz) Y (d i) (d k) (hShape k) hFar hPairNuc
      D ψ hψ hψA hψE (L + z)
  let d' := ionicMovedCentres d k (w - d k)
  have hW : (W, d') ∈ fixedShapeCentreLayouts m ν Q :=
    fixedShapeCentreLayouts_ionicMoved m ν Q Y W d k (w - d k) hShape hMove
  have hi : d' i = d i := by simp [d', ionicMovedCentres, hik]
  have hj : d' j = d j := by simp [d', ionicMovedCentres, hjk]
  have hk : d' k = w := by
    change d k + (if k = k then w - d k else 0) = w
    rw [if_pos rfl]
    abel
  have hOther : L ≤ dist w (d j) := by
    have hTri := dist_triangle w (d j) (d i)
    rw [dist_comm (d j) (d i), hDist] at hTri
    linarith only [hAway, hTri]
  have hFull : JoinedIn {X | groundEnergy m X < E} Y W := by
    apply hPath.mono
    intro X hX
    exact (show groundEnergy m X < D + F k from hX).trans_eq hLevel
  exact ⟨w, W, (le_add_of_nonneg_right hzPos.le).trans hNorm,
    (le_add_of_nonneg_right hzPos.le).trans hAway, hOther, hW, hi, hj, hk, hProj, hMove, hFull⟩

end Isomerization
