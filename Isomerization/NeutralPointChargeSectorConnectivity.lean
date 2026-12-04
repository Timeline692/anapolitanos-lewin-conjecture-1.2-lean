import Isomerization.NeutralPointChargeAttractiveHub
import Isomerization.PointChargeEdgeComponentGluing
import Isomerization.PointChargeEdgeComponentReverse

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The strict negative Coulomb sector of a nonzero neutral finite
charge list is path connected in the space of labelled collision-free layouts. -/
theorem isPathConnected_negativePointChargeSector {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hSum : ∑ a, q a = 0) (hq : q ≠ 0) :
    IsPathConnected (negativePointChargeSector q) := by
  classical
  obtain ⟨j, hj, hMax, hHub⟩ := exists_maximum_charge_attractive_hub q hSum hq
  obtain ⟨p, hp'⟩ := exists_attractive_partner_of_sum_zero q hSum j hj
  have hp : q p * q j < 0 := by simpa only [mul_comm] using hp'
  have hNe {a b : ι} (h : q a * q b < 0) : a ≠ b := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt h
  have hIncident (a : ι) (ha : q a * q j < 0) :
      pointChargeAttractiveEdgeComponent q a j = pointChargeAttractiveEdgeComponent q p j := by
    by_cases hAp : a = p
    · subst a
      rfl
    exact pointChargeAttractiveEdgeComponent_eq_of_two_approaches q (Ne.symm hAp)
      (hNe ha).symm (hNe hp).symm (hNe ha).symm (hNe hp).symm ha hp (fun _ => hMax p)
  have hAll (a b : ι) (hab : q a * q b < 0) :
      pointChargeAttractiveEdgeComponent q a b = pointChargeAttractiveEdgeComponent q p j := by
    by_cases ha : a = j
    · subst a
      have hbj : q b * q j < 0 := by simpa only [mul_comm] using hab
      exact (pointChargeAttractiveEdgeComponent_eq_swap q hab).trans (hIncident b hbj)
    by_cases hb : b = j
    · subst b
      exact hIncident a hab
    obtain ⟨k, hk, hka, hkb⟩ := hHub a b hab ha hb
    have hkj : q k * q j < 0 := by simpa only [mul_comm] using hk
    exact (pointChargeAttractiveEdgeComponent_eq_of_two_approaches q hka (hNe hab).symm
      hkb.symm (Ne.symm ha) (hNe hk) hab hkj (fun h => (hb h).elim)).trans (hIncident k hkj)
  refine isPathConnected_iff.mpr ⟨negativePointChargeSector_nonempty q hSum hq, ?_⟩
  intro u hu v hv
  obtain ⟨a, b, hab, hU⟩ := exists_mem_pointChargeAttractiveEdgeComponent q hu
  obtain ⟨c, d, hcd, hV⟩ := exists_mem_pointChargeAttractiveEdgeComponent q hv
  rw [hAll a b hab] at hU
  rw [hAll c d hcd] at hV
  exact joinedIn_of_mem_pointChargeAttractiveEdgeComponent hp hU hV

end Isomerization
