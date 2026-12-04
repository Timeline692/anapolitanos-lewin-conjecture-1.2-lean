import Isomerization.NeutralThreeSwitchRay
import Isomerization.NeutralThreeFragmentFirstContactDeparture

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The quantitative statement required at the actual change of close
pair. The input and output are points on a true molecular path. -/
def HasNeutralThreeContactMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (i j k : ι) : Prop :=
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  ∃ δ Z : ℝ, 0 < δ ∧ 1 ≤ Z ∧ ∀ z ≥ Z,
    ∃ (e : {e : Spatial // ‖e‖ = 1}) (T : ℝ),
      ∀ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
        c j - c i = z ^ (16 : ℕ) • e.val → T ≤ dist (c i) (c k) → T ≤ dist (c j) (c k) →
        groundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) < F i + F j ∧
        ∃ (b a : ι) (W : Configuration m) (d : ι → Spatial),
          ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ∧
          (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
          dist (d i) (d j) = z ^ (16 : ℕ) ∧ dist (d k) (d b) = z ∧
          (∀ l, dist (W.val l) (d (ν l)) ≤ z / 32) ∧
          JoinedIn {X | groundEnergy m X < E} Y W ∧
          let M := nuclearSubset m ν {b, k}
          let τ := nuclearSubsetInsertLabel m ν b {k}
          closedDirichletGroundEnergy M (nuclearSubsetConfiguration m W ν {b, k})
            (clusterOccupationSector (z / 10) (d ∘ closePairFragmentLabel b k)
              (neutralFragmentAllocation M τ)) ≤ F b + F k - 2 * δ / z ^ (6 : ℕ)

set_option maxHeartbeats 9500000 in
/-- Once the uniform Dirichlet margin is available at the exact contact
configuration, the spectator departure finishes the three-fragment
switch with arbitrary final spectator clearance. -/
theorem hasNeutralThreeSwitchRay_of_contactMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (hν : Function.Surjective ν) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hMargin : HasNeutralThreeContactMargin m ν Q i j k) :
    HasNeutralThreeSwitchRay m ν Q i j k := by
  obtain ⟨δ, Z, hδ, hZ, hMargin⟩ := hMargin
  obtain ⟨S, _, hDepart⟩ := exists_neutralFirstContact_pair_departure m ν hν hij hik hjk hCover Q hOpt hδ
  intro R hR
  let z := max R (max Z S)
  have hRz : R ≤ z := le_max_left _ _
  have hz₁ : 1 ≤ z := hR.trans hRz
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  have hZz : Z ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hSz : S ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hScale : z ≤ z ^ (16 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ (16 : ℕ))
  obtain ⟨e, T, hRay⟩ := hMargin z hZz
  refine ⟨z ^ (16 : ℕ), T, hRz.trans hScale, e, ?_⟩
  intro Y c hY hDir hIK hJK
  obtain ⟨hOldPair, b, a, W, d, hChoice, hW, hOld, hNear, hNuc, hPath, hNew⟩ :=
    hRay Y c hY hDir hIK hJK
  obtain ⟨hNewPair, hGo⟩ := hDepart z hSz W d hW hOld hChoice hNear hNuc hNew
  have hStrict := hNewPair.trans_le (sub_le_self _ (div_nonneg hδ.le (pow_nonneg hz₀.le _)))
  refine ⟨hPath.source_mem, hOldPair, b, a, W, d, hChoice, hW, hPath.target_mem, ?_, hStrict, ?_⟩
  · rw [dist_comm (d b) (d k), hNear]
    exact hRz
  intro L
  obtain ⟨w, U, hNorm, _, _, hU, _, _, ha, hProj, _, hPath'⟩ := hGo L
  let c' := ionicMovedCentres d a (w - d a)
  have hNorm' : L ≤ ‖c' a‖ := by rwa [show c' a = w from ha]
  exact ⟨U, c', hU, hNorm', hProj, hPath.trans hPath'⟩

end Isomerization
