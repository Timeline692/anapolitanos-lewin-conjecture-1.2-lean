import Isomerization.ClusterOccupationGeometry
import Isomerization.DirichletSectorVariational
import Isomerization.FragmentTranslationBothEmptyCoulomb
import Isomerization.PhysicalNearestFragmentOccupation

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {n : ℕ}

/-- Inside the closed fixed-occupation sector the assigned labels are
the actual nearest labels. Two zero occupation counts give double emptiness. -/
theorem clusterOccupationClosedSector_subset_nearestPhysicalFragment_both_empty
    (c : ι → Spatial) {S r : ℝ} (hRoom : 2 * S < r)
    (hSep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) {a b : ι} (ha : q.val a = 0) (hb : q.val b = 0) :
    clusterOccupationClosedSector S c q ⊆
      spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b := by
  classical
  intro x hx
  obtain ⟨η, hη, hCell⟩ := (mem_clusterOccupationClosedSector S c q x).mp hx
  have hNearest (i : Fin n) : nearestPhysicalFragmentLabel c (x i) = η i :=
    nearestPhysicalFragmentLabel_eq_of_dist_le c hRoom hSep (η i) (x i) (hCell i)
  have hLabel (j : ι) (hj : q.val j = 0) (i : Fin n) : η i ≠ j := by
    rw [← hη, clusterAssignmentAllocation_apply] at hj
    intro h
    have hMem : i ∈ Finset.univ.filter (fun i => η i = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨i, hMem⟩)) hj
  have hEmpty (j : ι) (hj : q.val j = 0) :
      x ∈ spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) j := by
    simp only [spatialLabelEmptyRegion, mem_iInter, mem_setOf_eq, hNearest]
    exact hLabel j hj
  exact ⟨hEmpty a ha, hEmpty b hb⟩

/-- A Dirichlet state on a double-empty allocation has all its physical
mass on the actual nearest-centre double-empty event. -/
theorem closedMassOn_nearestPhysicalFragment_both_empty_eq_closedMass_of_sector
    (c : ι → Spatial) {S r : ℝ} (hRoom : 2 * S < r)
    (hSep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) {a b : ι} (ha : q.val a = 0) (hb : q.val b = 0)
    (u : sobolevGraphClosure n) (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector S c q)) :
    closedMassOn (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u = closedMass u := by
  let Ω := clusterOccupationClosedSector S c q
  let D := spatialLabelEmptyRegion (n := n) (nearestPhysicalFragmentLabel c) a ∩
    spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b
  have hΩ : IsClosed Ω := clusterOccupationClosedSector_isClosed S c q
  have hD : MeasurableSet D :=
    (spatialLabelEmptyRegion_measurableSet _ a (measurableSet_nearestPhysicalFragmentLabel_fiber c a)).inter
      (spatialLabelEmptyRegion_measurableSet _ b (measurableSet_nearestPhysicalFragmentLabel_fiber c b))
  have hSub : Ω ⊆ D := clusterOccupationClosedSector_subset_nearestPhysicalFragment_both_empty
    c hRoom hSep q ha hb
  have huΩ : u ∈ closedDirichletFormDomain Ω :=
    closedDirichletFormDomain_mono (clusterOccupationSector_subset_closedSector S c q) hu
  rw [closedMassOn, closedMass_eq_integral]
  refine Finset.sum_congr rfl fun s _ => ?_
  let f (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  have hOff : (u.val (s, none) : Positions n → ℂ) =ᵐ[volume.restrict Dᶜ] (fun _ => 0) := by
    have hAe := (ae_restrict_iff' hΩ.measurableSet.compl).mp
      (closedDirichletFormDomain_jetEntry_ae_zero hΩ huΩ (s, none))
    apply (ae_restrict_iff' hD.compl).mpr
    filter_upwards [hAe] with x hx
    intro hDx
    exact hx (fun hΩx => hDx (hSub hΩx))
  have hExterior : (∫ x in Dᶜ, f x) = 0 := by
    calc
      _ = ∫ _ in Dᶜ, (0 : ℝ) := integral_congr_ae (hOff.mono fun x hx => by
        dsimp only [f]
        rw [hx, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)])
      _ = _ := by simp
  have hSplit := integral_add_compl hD (spinorL2_integrable_norm_sq (u.val (s, none)))
  change (∫ x in D, f x) + (∫ x in Dᶜ, f x) = ∫ x, f x at hSplit
  rwa [hExterior, add_zero] at hSplit

/-- At a closest pair with zero occupations in the fixed Dirichlet
sector, the actual signed Coulomb radial polarization has the inverse-cube
negative bound. The exceptional-electron allowance here is zero. -/
theorem closedFragmentTranslationCoulombExpectation_radial_polarization_le_of_dirichlet_both_empty
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {S r : ℝ} (hr : 0 < r) (hRoom : S < r / 8) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hCore : ∀ i, dist (Y.val i) (c (ν i)) ≤ r / 8)
    {a b : ι} (hab : a ≠ b) (hClosest : dist (c a) (c b) = r)
    (ha : ∃ i, ν i = a) (hb : ∃ j, ν j = b)
    (alloc : ElectronAllocation ι m.electrons) (hqa : alloc.val a = 0) (hqb : alloc.val b = 0)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1)
    (huS : u ∈ closedDirichletFormDomain (clusterOccupationSector S c alloc)) :
    let e := r⁻¹ • (c a - c b)
    let p := Pi.single a e
    let q := Pi.single b e
    let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
    iteratedDeriv 2 (E (p + q)) 0 - iteratedDeriv 2 (E (p - q)) 0 ≤ -(1 / (16 * r ^ 3)) := by
  have hSeparation : 2 * S < r := by linarith only [hr, hRoom]
  have hMass := (closedMassOn_nearestPhysicalFragment_both_empty_eq_closedMass_of_sector
    c hSeparation (fun _ _ hab => hSep _ _ hab) alloc hqa hqb u huS).trans hu
  refine closedFragmentTranslationCoulombExpectation_radial_polarization_le_of_both_empty
    m Y ν hr c hSep hCore hab hClosest ha hb u hu (δ := 0) ?_ ?_
  · norm_num
  · simpa only [sub_zero] using hMass.ge

end Isomerization
