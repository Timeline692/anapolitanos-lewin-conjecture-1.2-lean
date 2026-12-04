import Isomerization.CoulombMultiClusterChargedBoundaryCompletion
import Isomerization.MultiClusterNeutralOptimalEntranceConnection

open Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The physical pair-reference network at optimal neutral thresholds
is the remaining input to the full original Coulomb conjecture. -/
theorem conjecture12_of_neutralPairReference_network
    (hNetwork : ∀ {ι : Type} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
      (m : Molecule) (ν : Fin m.nuclei → ι),
      Function.Surjective ν → 0 < m.electrons → 3 ≤ Fintype.card ι →
      ∀ (Q : ∀ j, Configuration (nuclearFragment m ν j)),
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons →
        ∀ (γ G L : ℝ), 0 < γ → 1 ≤ G → 1 ≤ L →
        ∃ F : NeutralPairReferenceFamily m ν Q γ G L,
          ∀ a b (hab : a ≠ b) i j (hij : i ≠ j), JoinedIn
            {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
            (F.reference a b hab) (F.reference i j hij)) :
    conjecture12 := by
  apply conjecture12_of_multiCluster_neutralOptimal_fixedShape
  intro m i x c Q _ hCard hLevel hNeutral ν
  classical
  let I := NuclearClusterIndex x
  have hMore : 1 < Fintype.card (NuclearClusterIndex x) := by omega
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hMore
  letI : LinearOrder I := LinearOrder.lift' (fun a : I => a.out) (by
    intro a b hab
    exact (nuclearClusterLabel_out a).symm.trans ((congrArg ν hab).trans (nuclearClusterLabel_out b)))
  have hν : Function.Surjective ν := fun a => ⟨a.out, nuclearClusterLabel_out a⟩
  have hn : 0 < m.electrons := (m.positive i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m.charge j)) (Finset.mem_univ i))
  have hLevel' : fragmentThreshold (nuclearFragment m ν) Q m.electrons = c := hLevel
  have hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons := hNeutral.trans hLevel'.symm
  obtain ⟨R, _, hJoin⟩ := exists_multiCluster_fixedShape_connection_of_neutral_referenceFamily
    (ι := I) m ν hν hn Q (hNetwork m ν hν hn hCard Q hOpt)
  refine ⟨R, fun Y W cY cW hCY hCW hY hW hEY hEW => ?_⟩
  have hPath := hJoin Y W cY cW hCY hCW hY hW
    (by rw [hLevel']; exact hEY) (by rw [hLevel']; exact hEW)
  apply (hPath.map (continuous_anchorConfiguration i)).mono
  rintro _ ⟨Z, hZ, rfl⟩
  rw [mem_setOf_eq, groundEnergy_anchorConfiguration]
  exact (show groundEnergy m Z < _ from hZ).le.trans_eq hLevel'

end Isomerization
