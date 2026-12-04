import Isomerization.FragmentTranslationMixedRadialExpectation
import Isomerization.FragmentTranslationMixedRadialNuclear

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- At a closest pair with sufficiently large double-empty probability,
the actual frozen-state Coulomb mixed radial curvature is negative of
order `r⁻³`. The difference of the two second derivatives is four times
the mixed radial curvature. -/
theorem closedFragmentTranslationCoulombExpectation_radial_polarization_le_of_both_empty
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hCore : ∀ i, dist (Y.val i) (c (ν i)) ≤ r / 8)
    {a b : ι} (hab : a ≠ b) (hClosest : dist (c a) (c b) = r)
    (ha : ∃ i, ν i = a) (hb : ∃ j, ν j = b)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) {δ : ℝ}
    (hSmall : fragmentTranslationMixedRadialElectronicBound m * δ ≤ 1 / 64)
    (hEmpty : 1 - δ ≤ closedMassOn
      (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u) :
    let e := r⁻¹ • (c a - c b)
    let p := Pi.single a e
    let q := Pi.single b e
    let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
    iteratedDeriv 2 (E (p + q)) 0 - iteratedDeriv 2 (E (p - q)) 0 ≤ -(1 / (16 * r ^ 3)) := by
  intro e p q E
  have he : ‖e‖ = 1 := by
    have h := (dist_eq_norm (c a) (c b)).symm.trans hClosest
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, h, inv_mul_cancel₀ hr.ne']
  have hN := fragmentTranslationMixedRadialNuclearKernel_le_neg m Y ν hr c hSep hCore hab hClosest ha hb
  have hI := (fragmentTranslationMixedRadialPhysicalKernel_integral_le_of_both_empty
    m Y hr c hSep hab e he u hu hEmpty).2
  have hE : fragmentTranslationMixedRadialElectronicBound m / r ^ 3 * δ ≤ 1 / (64 * r ^ 3) := by
    calc
      _ = (fragmentTranslationMixedRadialElectronicBound m * δ) / r ^ 3 := by ring
      _ ≤ (1 / 64) / r ^ 3 := div_le_div_of_nonneg_right hSmall (by positivity)
      _ = _ := by ring
  have hExact := closedFragmentTranslationCoulombExpectation_radial_polarization m Y hr c a b e u
  change iteratedDeriv 2 (E (p + q)) 0 - iteratedDeriv 2 (E (p - q)) 0 =
      4 * (∫ x, fragmentTranslationMixedRadialPhysicalKernel m Y r (c a) (c b) e x *
        spinMassDensity (fun s z => u.val (s, none) z) x) at hExact
  rw [hExact]
  calc
    _ ≤ 4 * (-(1 / (32 * r ^ 3)) + 1 / (64 * r ^ 3)) :=
      mul_le_mul_of_nonneg_left (hI.trans (add_le_add hN hE)) (by norm_num)
    _ = _ := by ring

end Isomerization
