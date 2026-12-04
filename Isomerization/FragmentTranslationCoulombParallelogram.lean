import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem fragmentTranslationPairVelocity_add_sub (r : ℝ) (c h k : ι → Spatial)
    (z w : Spatial) :
    fragmentTranslationPairVelocity r c (h + k) z w =
      fragmentTranslationPairVelocity r c h z w + fragmentTranslationPairVelocity r c k z w ∧
    fragmentTranslationPairVelocity r c (h - k) z w =
      fragmentTranslationPairVelocity r c h z w - fragmentTranslationPairVelocity r c k z w := by
  constructor
  · simp only [fragmentTranslationPairVelocity, fragmentTranslationOffset, Pi.add_apply,
      smul_add, Finset.sum_add_distrib]
    abel
  · simp only [fragmentTranslationPairVelocity, fragmentTranslationOffset, Pi.sub_apply,
      smul_sub, Finset.sum_sub_distrib]
    abel

/-- The second derivative of a single translated pair is quadratic in
the displacement direction, including at the totalized coincidence value. -/
theorem fragmentTranslationCoulombPairCurvature_parallelogram (r : ℝ) (c q h k : ι → Spatial)
    (z w : Spatial) :
    fragmentTranslationCoulombPairCurvature r c q (h + k) z w +
      fragmentTranslationCoulombPairCurvature r c q (h - k) z w =
        2 * (fragmentTranslationCoulombPairCurvature r c q h z w +
          fragmentTranslationCoulombPairCurvature r c q k z w) := by
  obtain ⟨hAdd, hSub⟩ := fragmentTranslationPairVelocity_add_sub r c h k z w
  simp only [fragmentTranslationCoulombPairCurvature, hAdd, hSub, radialCoulombForceFirst,
    inner_add_left, inner_sub_left, norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem zero_mem_fragmentTranslationAffineLineDomain {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C) (h : ι → Spatial) :
    0 ∈ fragmentTranslationAffineLineDomain r C 0 h := by
  simp only [fragmentTranslationAffineLineDomain, Set.mem_setOf_eq, zero_smul,
    add_zero, Pi.zero_apply, norm_zero, Finset.sum_const_zero]
  positivity

/-- At zero the actual Coulomb second derivative equals the signed
sum of its pair integrals on every line through the reference layout. -/
theorem iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_zero_eq_curvature
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c h : ι → Spatial)
    (u : sobolevGraphClosure m.electrons) :
    iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (t • h) u) 0 =
      closedFragmentTranslationCoulombCurvature m Y r c 0 h u := by
  obtain ⟨C, hC, hDeriv⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := ι)
  simpa only [zero_add, zero_smul] using
    (hDeriv r hr c 0 h m Y u 0 (zero_mem_fragmentTranslationAffineLineDomain hr hC h)).2.2

set_option maxHeartbeats 1000000 in
/-- The physical closed-state Coulomb curvature satisfies the
parallelogram law for translation directions through the reference layout. -/
theorem closedFragmentTranslationCoulombCurvature_parallelogram
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c h k : ι → Spatial)
    (u : sobolevGraphClosure m.electrons) :
    closedFragmentTranslationCoulombCurvature m Y r c 0 (h + k) u +
      closedFragmentTranslationCoulombCurvature m Y r c 0 (h - k) u =
        2 * (closedFragmentTranslationCoulombCurvature m Y r c 0 h u +
          closedFragmentTranslationCoulombCurvature m Y r c 0 k u) := by
  obtain ⟨C, hC, hDeriv⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := ι)
  let J := Fin m.nuclei ⊕ Fin m.electrons
  let F (d : ι → Spatial) (s : Spins m.electrons) (i j : J) (x : Positions m.electrons) :=
    fragmentTranslationCoulombPairCurvature r c 0 d
      (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) *
        ‖u.val (s, none) x‖ ^ 2
  have hInt (d : ι → Spatial) (s : Spins m.electrons) (i j : J) : Integrable (F d s i j) := by
    simpa only [zero_smul, add_zero] using
      (hDeriv r hr c 0 d m Y u s i j 0 (zero_mem_fragmentTranslationAffineLineDomain hr hC d)).2.1
  have hPair (s : Spins m.electrons) (i j : J) :
      (∫ x, F (h + k) s i j x) + (∫ x, F (h - k) s i j x) =
        2 * ((∫ x, F h s i j x) + ∫ x, F k s i j x) := by
    rw [← integral_add (hInt (h + k) s i j) (hInt (h - k) s i j),
      ← integral_add (hInt h s i j) (hInt k s i j), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F, Pi.add_apply]
    rw [← add_mul, ← add_mul, ← mul_assoc, fragmentTranslationCoulombPairCurvature_parallelogram]
  let G (d : ι → Spatial) (s : Spins m.electrons) (i j : J) :=
    moleculeCoulombPairCharge m m.electrons i j * ∫ x, F d s i j x
  change (∑ s, ∑ i, ∑ j, G (h + k) s i j) + (∑ s, ∑ i, ∑ j, G (h - k) s i j) =
    2 * ((∑ s, ∑ i, ∑ j, G h s i j) + ∑ s, ∑ i, ∑ j, G k s i j)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  dsimp only [G]
  rw [← mul_add, hPair, ← mul_add]
  ring

/-- The actual second derivatives of the transported Coulomb expectation
obey the parallelogram law along any two fragment translation directions. -/
theorem closedFragmentTranslationCoulombExpectation_parallelogram (m : Molecule)
    (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c h k : ι → Spatial)
    (u : sobolevGraphClosure m.electrons) :
    let D (d : ι → Spatial) :=
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (t • d) u) 0
    D (h + k) + D (h - k) = 2 * (D h + D k) := by
  dsimp only
  simp only [iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_zero_eq_curvature m Y hr]
  exact closedFragmentTranslationCoulombCurvature_parallelogram m Y hr c h k u

end Isomerization
