import Isomerization.CoulombNeutralThreeSwitchReduction
import Isomerization.MultiClusterNeutralPhysicalSwitchLift
import Isomerization.NeutralThreeRawReferenceMargin

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 8500000 in
/-- The uniform Dirichlet margin at the three-fragment first contact
implies Conjecture 1.2 for the original labelled Coulomb model. -/
theorem conjecture12_of_neutralThreeContactMargin
    (hMargin : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (m : Molecule) (ν : Fin m.nuclei → ι), Function.Surjective ν →
      ∀ (Q : ∀ a, Configuration (nuclearFragment m ν a)) {i j k : ι},
        i ≠ j → i ≠ k → j ≠ k → (∀ a : ι, a = i ∨ a = j ∨ a = k) →
        (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons →
        HasNeutralThreeContactMargin m ν Q i j k) :
    conjecture12 := by
  apply conjecture12_of_neutralPairReference_three_switches
  intro ι _ _ _ m ν hν _ Q hOpt γ G R F i j k hij hik hjk
  apply joinedIn_neutralReferences_of_induced_three_switch m ν hν Q hOpt F hij hik hjk
  intro P hτ hIJ hIK hJK hThree hP
  exact hasNeutralThreeSwitchRay_of_contactMargin _ _ hτ P hIJ hIK hJK hThree hP
    (hMargin _ _ hτ P hIJ hIK hJK hThree hP)

/-- It suffices to derive the prospective pair's Dirichlet margin
from the exact normalized raw trial at the physical contact. -/
theorem conjecture12_of_neutralThreeRawReferenceMargin
    (hRaw : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (m : Molecule) (ν : Fin m.nuclei → ι), Function.Surjective ν →
      ∀ (Q : ∀ a, Configuration (nuclearFragment m ν a)) {i j k : ι},
        i ≠ j → i ≠ k → j ≠ k → (∀ a : ι, a = i ∨ a = j ∨ a = k) →
        (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons →
        HasNeutralThreeRawReferenceMargin m ν Q i j k) :
    conjecture12 := by
  apply conjecture12_of_neutralThreeContactMargin
  intro ι _ _ m ν hν Q i j k hij hik hjk hCover hOpt
  exact hasNeutralThreeContactMargin_of_rawReferenceMargin m ν hν Q hij hik hjk hCover hOpt
    (hRaw m ν hν Q hij hik hjk hCover hOpt)

end Isomerization
