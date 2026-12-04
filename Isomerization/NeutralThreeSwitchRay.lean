import Isomerization.NeutralThreeFragmentInitialReadiness

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- A three-fragment switch leaves the entering fragment bound to one
member of the original pair. The other member can reach arbitrary
clearance while preserving the new pair projection. -/
def NeutralThreeSwitchFrom
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (i j k : ι) (R : ℝ) (Y : Configuration m) : Prop :=
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  ∃ (b a : ι) (W : Configuration m) (d : ι → Spatial),
    ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) ∧
    (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
    groundEnergy m W < E ∧ R ≤ dist (d b) (d k) ∧
    groundEnergy (nuclearSubset m ν {b, k}) (nuclearSubsetConfiguration m W ν {b, k}) < F b + F k ∧
    ∀ L : ℝ, ∃ (U : Configuration m) (c : ι → Spatial),
      (U, c) ∈ fixedShapeCentreLayouts m ν Q ∧ L ≤ ‖c a‖ ∧
      nuclearSubsetConfiguration m U ν {b, k} = nuclearSubsetConfiguration m W ν {b, k} ∧
      JoinedIn {X | groundEnergy m X < E} Y U

/-- The physical three-fragment input. The initial spectator distance
can be chosen after the old pair has been fixed. -/
def HasNeutralThreeSwitchRay
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (i j k : ι) : Prop :=
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  ∀ R : ℝ, 1 ≤ R →
    ∃ d T : ℝ, R ≤ d ∧ ∃ e : {e : Spatial // ‖e‖ = 1},
      ∀ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
        c j - c i = d • e.val → T ≤ dist (c i) (c k) → T ≤ dist (c j) (c k) →
        groundEnergy m Y < E ∧
        groundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) < F i + F j ∧
        NeutralThreeSwitchFrom m ν Q i j k R Y

end Isomerization
