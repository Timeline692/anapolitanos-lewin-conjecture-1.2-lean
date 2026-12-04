import Isomerization.FragmentTranslationPolarizedForce
import Isomerization.FragmentTranslationEnergyPolarizationCentering
import Isomerization.FragmentTranslationEnergyHessianTail
import Isomerization.ClosedRealMultiplierMassPair

open Filter Set MeasureTheory
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The exact centred mixed derivative at the undisplaced geometry. A
mass-one state and a rigidly supported multiplier give a mass-orthogonal
closed perturbation with the physical Coulomb force integral. -/
theorem hasDerivAt_closedFragmentTranslationEnergyPolarization_centered_real_multiplier
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c h : ι → Spatial)
    (Ω : Set (Positions m.electrons)) (u v : sobolevGraphClosure m.electrons)
    (g : Positions m.electrons → ℝ) (hΩ : IsClosed Ω) (hv : v ∈ closedDirichletFormDomain Ω)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8)
    (hu : closedMass u = 1)
    (hMass : ∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
      fun x => g x • u.val (s, none) x) :
    let J := fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let ρ := spinMassDensity (fun s x => u.val (s, none) x)
    let μ := ∫ x, g x * ρ x
    let w := v - (μ : ℂ) • u
    (closedMassPair m.electrons u w).re = 0 ∧
      HasDerivAt (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w)
        ((∫ x, g x * K x * ρ x) - μ * deriv J 0) 0 := by
  intro J K ρ μ w
  obtain ⟨C₁, hC₁, hForce⟩ :=
    exists_hasDerivAt_closedFragmentTranslationEnergyPolarization_of_rigid_multiplier (ι := ι) m
  obtain ⟨C₂, hC₂, hCen⟩ := exists_closedFragmentTranslationEnergyPolarization_centering (ι := ι)
  obtain ⟨C₃, hC₃, hSmooth⟩ :=
    exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  have hAt (C : ℝ) (hC : 0 < C) :
      (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C (0 : ι → Spatial) h := by
    simp only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero,
      Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hP : HasDerivAt (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u v)
      (∫ x, g x * K x * ρ x) 0 := by
    simpa only [zero_add, zero_smul] using
      (hForce r hr c 0 h Y Ω u v g hΩ hv hSep hRigid hMass 0 (hAt C₁ hC₁)).2
  have hJ : HasDerivAt J (deriv J 0) 0 := by
    have hD := (hSmooth r hr c 0 h Y u).contDiffAt
      ((isOpen_fragmentTranslationAffineLineDomain r C₃ 0 h).mem_nhds (hAt C₃ hC₃))
    have hE : ContDiffAt ℝ 2 J 0 := by simpa only [J, zero_add] using hD
    exact (hE.differentiableAt (by norm_num)).hasDerivAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ fragmentTranslationAffineLineDomain r C₂ (0 : ι → Spatial) h :=
    (isOpen_fragmentTranslationAffineLineDomain r C₂ 0 h).mem_nhds (hAt C₂ hC₂)
  refine ⟨closedMassPair_re_centered_real_multiplier u v g hu hMass, ?_⟩
  apply (hP.sub (hJ.const_mul μ)).congr_of_eventuallyEq
  filter_upwards [hNear] with t ht
  have hSmall : (∑ a, ‖(t • h) a‖) < r / (2 * C₂) := by
    have hBound : (∑ a, ‖((0 : ι → Spatial) + t • h) a‖) < r / (2 * C₂) := ht
    simpa only [zero_add] using hBound
  exact hCen r hr c (t • h) hSmall.le m Y u v μ

end Isomerization
