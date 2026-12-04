import Isomerization.FragmentTranslationEnergyExpectation
import Isomerization.FragmentTranslationOccupationKinetic
import Isomerization.FragmentTranslationCoulombRotatedTrace

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- On a fixed occupation sector in the rigid cores, the frozen full
energy and its Coulomb part have the same curvature on every line. -/
theorem iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_eq_coulomb_of_mem_occupationSector
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c y h : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {s : ℝ} (hs : s < r / 8) (q : ElectronAllocation ι m.electrons)
    {u : sobolevGraphClosure m.electrons} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q))
    (t : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (y + v • h) u) t =
      iteratedDeriv 2 (fun v : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (y + v • h) u) t := by
  let V (v : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (y + v • h) u
  let T₀ := closedFragmentTranslationKineticExpectation r c y u
  have hE : (fun v : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (y + v • h) u) =
      fun v => T₀ + V v := by
    funext v
    rw [closedFragmentTranslationEnergyExpectation, closedFragmentTranslationKineticExpectation_eq_of_mem_occupationSector
      r hr c (y + v • h) y hSep hs q hu]
  rw [hE, iteratedDeriv_const_add (by decide : 0 < (2 : ℕ))]

/-- In the physical fixed sector, the actual frozen ground-trial
curvature has exact zero trace in every spatial orthonormal frame. -/
theorem sum_iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_eq_zero_of_mem_occupationSector
    [DecidableEq ι] (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {s : ℝ} (hs : s < r / 8) (q : ElectronAllocation ι m.electrons)
    {u : sobolevGraphClosure m.electrons} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q))
    (B : OrthonormalBasis (Fin 3) ℝ Spatial) :
    ∑ j : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c
      (t • (Pi.single j.1 (B j.2) : ι → Spatial)) u) 0 = 0 := by
  have hLine (j : ι × Fin 3) :
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c
        (t • (Pi.single j.1 (B j.2) : ι → Spatial)) u) 0 =
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (t • (Pi.single j.1 (B j.2) : ι → Spatial)) u) 0 := by
    simpa only [zero_add] using
      iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_eq_coulomb_of_mem_occupationSector
        m Y hr c 0 (Pi.single j.1 (B j.2)) hSep hs q hu 0
  simp_rw [hLine]
  exact sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalTrace m Y r hr c u B

end Isomerization
