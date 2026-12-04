import Isomerization.CoulombNeutralReferenceNetworkReduction
import Isomerization.MultiClusterNeutralReferenceGraph

open Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- One physical switch from the incoming pair to either other pair
within each triple suffices for Conjecture 1.2. The charged and neutral
entrances, label reversal, and nonoverlapping pairs are connected by the
reference family. -/
theorem conjecture12_of_neutralPairReference_three_switches
    (hSwitch : ∀ {ι : Type} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
      (m : Molecule) (ν : Fin m.nuclei → ι),
      Function.Surjective ν → 0 < m.electrons →
      ∀ (Q : ∀ j, Configuration (nuclearFragment m ν j)),
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons →
        ∀ (γ G L : ℝ) (F : NeutralPairReferenceFamily m ν Q γ G L)
          (a b k : ι) (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k),
          let S := {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
          JoinedIn S (F.reference a b hab) (F.reference a k hak) ∨
            JoinedIn S (F.reference a b hab) (F.reference b k hbk)) :
    conjecture12 := by
  apply conjecture12_of_neutralPairReference_network
  intro ι _ _ _ m ν hν hn _ Q hOpt γ G L hγ _ _
  obtain ⟨F⟩ := exists_neutralPairReferenceFamily m ν hν Q hγ hOpt G L
  let S := {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
  have hNet := joinedIn_neutralPairReference_of_three_switches (S := S) F.reference
    (fun a b h => F.strict a b h)
    (fun a b hab => joinedIn_neutralPairReference_swap m ν hν Q hOpt F hab)
    (hSwitch m ν hν hn Q hOpt γ G L F)
  exact ⟨F, fun a b hab i j hij => hNet a b i j hab hij⟩

end Isomerization
