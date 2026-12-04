import Isomerization.NeutralThreeFragmentPostContactDeparture
import Isomerization.MultiClusterStrictNeutralPairReferenceConnection

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- With only one label outside the pair, remote spectator placement
requires just the norm bound at that label. -/
theorem areRemoteSpectatorSites_of_third_label
    {ι : Type*} [DecidableEq ι] {i j k : ι} {c : ι → Spatial} {L : ℝ}
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) (hNorm : L ≤ ‖c k‖) :
    AreRemoteSpectatorSites ({i, j} : Finset ι) L c := by
  have hOnly (a : NuclearSubsetSpectator ({i, j} : Finset ι)) : a.val = k := by
    rcases hCover a.val with ha | ha | ha
    · exact (a.property (Finset.mem_insert.mpr (Or.inl ha))).elim
    · exact (a.property (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ha)))).elim
    · exact ha
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · rw [hOnly a]
    exact hNorm
  · exact (hab (Subtype.ext ((hOnly a).trans (hOnly b).symm))).elim

set_option maxHeartbeats 4500000 in
/-- At either labelled first contact, a new-pair Dirichlet margin
gives a strict isolated pair and allows the other old label to depart.
The departure has the same new-pair projection at both endpoints. -/
theorem exists_neutralFirstContact_pair_departure
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {δ : ℝ} (hδ : 0 < δ) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ z₀ : ℝ, 8 ≤ z₀ ∧ ∀ z ≥ z₀, ∀ (Y : Configuration m) (d : ι → Spatial),
      (Y, d) ∈ fixedShapeCentreLayouts m ν Q →
      dist (d i) (d j) = z ^ (16 : ℕ) →
      ∀ {b a : ι}, (b = i ∧ a = j) ∨ (b = j ∧ a = i) →
      dist (d k) (d b) = z → (∀ l, dist (Y.val l) (d (ν l)) ≤ z / 32) →
      let M := nuclearSubset m ν {b, k}
      let σ := nuclearSubsetInsertLabel m ν b {k}
      let D := fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons +
        fragmentGroundEnergy (nuclearFragment m ν k) (Q k) (nuclearFragment m ν k).electrons
      closedDirichletGroundEnergy M (nuclearSubsetConfiguration m Y ν {b, k})
        (clusterOccupationSector (z / 10) (d ∘ closePairFragmentLabel b k)
          (neutralFragmentAllocation M σ)) ≤ D - 2 * δ / z ^ (6 : ℕ) →
      groundEnergy M (nuclearSubsetConfiguration m Y ν {b, k}) < D - δ / z ^ (6 : ℕ) ∧
      ∀ L : ℝ, ∃ (w : Spatial) (W : Configuration m),
        let c := ionicMovedCentres d a (w - d a)
        L ≤ ‖w‖ ∧ L ≤ dist w (d b) ∧ L ≤ dist w (d k) ∧
        (W, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c b = d b ∧ c k = d k ∧ c a = w ∧
        nuclearSubsetConfiguration m W ν {b, k} = nuclearSubsetConfiguration m Y ν {b, k} ∧
        (∀ l, W.val l = Y.val l + if ν l = a then w - d a else 0) ∧
        JoinedIn {X | groundEnergy m X < E} Y W := by
  intro E
  have hLeft (a : ι) : a = i ∨ a = k ∨ a = j := by
    rcases hCover a with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hRight (a : ι) : a = j ∨ a = k ∨ a = i := by
    rcases hCover a with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨ZI, hZI, hI⟩ :=
    exists_neutralPostContact_pair_departure m ν hν hik hij hjk.symm hLeft Q hOpt hδ
  obtain ⟨ZJ, _, hJ⟩ :=
    exists_neutralPostContact_pair_departure m ν hν hjk hij.symm hik.symm hRight Q hOpt hδ
  refine ⟨max ZI ZJ, hZI.trans (le_max_left _ _), fun z hz Y d hShape hOld b a hLabels hNear hNuc => ?_⟩
  rcases hLabels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hI z ((le_max_left _ _).trans hz) Y d hShape
      ((dist_comm _ _).trans hNear) ((dist_comm _ _).trans hOld) hNuc
  · exact hJ z ((le_max_right _ _).trans hz) Y d hShape
      ((dist_comm _ _).trans hNear) hOld hNuc

end Isomerization
