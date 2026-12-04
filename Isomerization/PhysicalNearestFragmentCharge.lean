import Isomerization.PhysicalLabelledEmptyCharge

open Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

private def isFirstNearestFragment (c : ι → Spatial) (z : Spatial) (a : ι) : Prop :=
  (∀ b, dist z (c a) ≤ dist z (c b)) ∧ (∀ b, b < a → dist z (c a) < dist z (c b))

private theorem existsUnique_firstNearestFragment (c : ι → Spatial) (z : Spatial) :
    ∃! a, isFirstNearestFragment c z a := by
  classical
  obtain ⟨a₀, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset ι)
    (fun a => dist z (c a)) Finset.univ_nonempty
  let S := Finset.univ.filter (fun a => dist z (c a) = dist z (c a₀))
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let a := S.min' hS
  have haMem : a ∈ S := Finset.min'_mem S hS
  have ha : dist z (c a) = dist z (c a₀) := (Finset.mem_filter.mp haMem).2
  have hLe (b : ι) : dist z (c a) ≤ dist z (c b) := ha.le.trans (hMin b (Finset.mem_univ _))
  have hLt (b : ι) (hb : b < a) : dist z (c a) < dist z (c b) := by
    apply lt_of_le_of_ne (hLe b)
    intro he
    have hB : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm.trans ha⟩
    exact (not_lt_of_ge (Finset.min'_le S b hB)) hb
  refine ⟨a, ⟨hLe, hLt⟩, fun b hb => ?_⟩
  rcases lt_trichotomy b a with h | h | h
  · exact (not_lt_of_ge (hb.1 a) (hLt b h)).elim
  · exact h
  · exact (not_lt_of_ge (hLe b) (hb.2 a h)).elim

/-- Assign each spatial point to a nearest centre, breaking ties by the
fixed order of the fragment labels. -/
def nearestPhysicalFragmentLabel (c : ι → Spatial) (z : Spatial) : ι :=
  Classical.choose (existsUnique_firstNearestFragment c z)

theorem nearestPhysicalFragmentLabel_dist_le (c : ι → Spatial) (z : Spatial) (b : ι) :
    dist z (c (nearestPhysicalFragmentLabel c z)) ≤ dist z (c b) :=
  (Classical.choose_spec (existsUnique_firstNearestFragment c z)).1.1 b

theorem measurableSet_nearestPhysicalFragmentLabel_fiber (c : ι → Spatial) (a : ι) :
    MeasurableSet {z | nearestPhysicalFragmentLabel c z = a} := by
  have hEq : {z | nearestPhysicalFragmentLabel c z = a} =
      (⋂ b : ι, {z | dist z (c a) ≤ dist z (c b)}) ∩
        ⋂ b : {b : ι // b < a}, {z | dist z (c a) < dist z (c b.val)} := by
    ext z
    have ha := Classical.choose_spec (existsUnique_firstNearestFragment c z)
    change (nearestPhysicalFragmentLabel c z = a) ↔ _
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq, Subtype.forall]
    change (nearestPhysicalFragmentLabel c z = a) ↔ isFirstNearestFragment c z a
    constructor
    · intro he
      exact he ▸ ha.1
    · exact fun h => (ha.2 a h).symm
  rw [hEq]
  exact (MeasurableSet.iInter fun b => measurableSet_le (continuous_id.dist continuous_const).measurable
    (continuous_id.dist continuous_const).measurable).inter
    (MeasurableSet.iInter fun b => measurableSet_lt (continuous_id.dist continuous_const).measurable
      (continuous_id.dist continuous_const).measurable)

/-- For the actual nearest-centre assignment, a high double-empty mass
gives the stated lower bound on the expected charge product. -/
theorem nearestPhysicalFragmentNetChargeProduct_integral_ge_of_both_empty
    (m : Molecule) (ν : Fin m.nuclei → ι) (c : ι → Spatial) (a b : ι)
    (ha : 1 ≤ (nuclearFragment m ν a).electrons) (hb : 1 ≤ (nuclearFragment m ν b).electrons)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) {δ : ℝ}
    (hEmpty : 1 - δ ≤ closedMassOn
      (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u) :
    1 - (1 + (m.electrons : ℝ) ^ 2) * δ ≤ ∫ x,
      spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) a x *
        spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) b x *
        spinMassDensity (fun s x => u.val (s, none) x) x :=
  spatialLabelNetChargeProduct_integral_ge_of_both_empty m ν (nearestPhysicalFragmentLabel c)
    (measurableSet_nearestPhysicalFragmentLabel_fiber c) a b ha hb u hu hEmpty

end Isomerization
