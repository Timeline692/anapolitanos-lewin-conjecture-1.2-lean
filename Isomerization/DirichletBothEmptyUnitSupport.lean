import Isomerization.DirichletBothEmptyRadialForce
import Isomerization.FragmentTranslationBothEmptyDirection
import Isomerization.FragmentTranslationDirichletSectorSupport
import Isomerization.FragmentTranslationDirichletTrace
import Isomerization.FragmentTranslationEnergyHessianTail
import Isomerization.FragmentTranslationUnitLine

open Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

set_option maxHeartbeats 900000 in
/-- With two empty closest fragments, the normalized fixed-sector
ground state itself supplies a negative unit line of the moving
Dirichlet-sector energy. -/
theorem exists_dirichlet_both_empty_negative_unit_support
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {s r : ℝ} (hr : 0 < r) (hs : s < r / 8) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hCore : ∀ i, dist (Y.val i) (c (ν i)) ≤ r / 8)
    {a b : ι} (hab : a ≠ b) (hClosest : dist (c a) (c b) = r)
    (ha : ∃ i, ν i = a) (hb : ∃ j, ν j = b) (q : ElectronAllocation ι m.electrons)
    (hqa : q.val a = 0) (hqb : q.val b = 0)
    (u : sobolevGraphClosure m.electrons) (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q))
    (hm : closedMass u = 1)
    (hMin : closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q)) :
    ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
      g 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
      iteratedDeriv 2 g 0 ≤ -(1 / (256 * (Fintype.card (ι × Fin 3) : ℝ) * r ^ 3)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m,
        (∀ j, Z.val j = Y.val j + fragmentBlockDisplacement (t • v) (ν j)) ∧
        closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + fragmentBlockDisplacement (t • v)) q)
          ≤ g t := by
  let N := (Fintype.card (ι × Fin 3) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι × Fin 3)
  let e := r⁻¹ • (c a - c b)
  have he : ‖e‖ = 1 := by
    have hnrm := (dist_eq_norm (c a) (c b)).symm.trans hClosest
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hnrm, inv_mul_cancel₀ hr.ne']
  have hMix := closedFragmentTranslationCoulombExpectation_radial_polarization_le_of_dirichlet_both_empty
    m Y ν hr hs c hSep hCore hab hClosest ha hb q hqa hqb u hm hu
  let d := 1 / (16 * r ^ 3)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨h, hh, hNeg⟩ := exists_closedFragmentTranslationCoulomb_curvature_le_of_radial_polarization
    m Y hr c hab e he u d hd hMix
  let E := fun y : ι → Spatial => closedFragmentTranslationEnergyExpectation m Y r c y u
  have hCurvature : iteratedDeriv 2 (fun t : ℝ => E (t • h)) 0 ≤ -(d / (4 * N)) := by
    have hEq := iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_eq_coulomb_of_mem_occupationSector
      m Y hr c 0 h hSep hs q hu 0
    simp only [zero_add] at hEq
    change iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u) 0 ≤ _
    rw [hEq]
    exact hNeg
  obtain ⟨C, hC, hSmooth⟩ := exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  have hZero : (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C 0 h := by
    simp only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero,
      Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hDiff : ContDiffAt ℝ 2 (fun t : ℝ => E (t • h)) 0 := by
    simpa only [E, zero_add] using
      (hSmooth r hr c 0 h Y u).contDiffAt ((isOpen_fragmentTranslationAffineLineDomain r C 0 h).mem_nhds hZero)
  obtain ⟨v, hv, hvDiff, hvCurvature⟩ :=
    exists_unit_fragmentDisplacement_of_line_secondDerivative_le E h hh
      (by positivity : 0 < d / (4 * N)) hDiff hCurvature
  let g := fun t : ℝ => E (fragmentBlockDisplacement (t • v))
  have hg₀ : g 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) := by
    have hBlock : fragmentBlockDisplacement (0 : FragmentDisplacements ι) = 0 := by
      funext j
      ext i
      rfl
    simpa only [g, E, zero_smul, hBlock] using
      closedFragmentTranslationEnergyExpectation_zero_eq_dirichletGround m Y r c (clusterOccupationSector s c q) u hMin
  have hScale : -(d / (4 * N)) / 4 = -(1 / (256 * N * r ^ 3)) := by
    dsimp only [d]
    ring
  have hCv : iteratedDeriv 2 g 0 ≤ -(1 / (256 * N * r ^ 3)) := hvCurvature.trans_eq hScale
  refine ⟨v, g, hv, hvDiff, hg₀, hCv, ?_⟩
  obtain ⟨C', hC', hSupport⟩ := exists_fragmentTranslation_closedDirichletOccupation_trialEnergies (ι := ι)
  let H (t : ℝ) := ∑ j, ‖fragmentBlockDisplacement (t • v) j‖
  have hH : Continuous H := continuous_finset_sum _ fun j _ =>
    ((continuous_fragmentBlockDisplacement j).comp (continuous_id.smul continuous_const)).norm
  have hH₀ : H 0 < r / (2 * C') := by
    have hZ (j : ι) : fragmentBlockDisplacement (0 : FragmentDisplacements ι) j = 0 := rfl
    simp only [H, zero_smul, hZ, norm_zero, Finset.sum_const_zero]
    positivity
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), H t < r / (2 * C') :=
    hH.continuousAt (isOpen_Iio.mem_nhds hH₀)
  filter_upwards [hNear] with t ht
  let y := fragmentBlockDisplacement (t • v)
  obtain ⟨Z, hZ, _, hTrial⟩ := hSupport r hr s hs.le c y ht.le hSep m Y ν hCore q
  exact ⟨Z, hZ, hTrial u hu hm⟩

end Isomerization
