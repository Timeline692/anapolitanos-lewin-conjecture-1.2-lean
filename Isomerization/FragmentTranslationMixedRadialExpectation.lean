import Isomerization.FragmentTranslationMixedRadialKernel
import Isomerization.SeparatedEnergy

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual difference of the two Coulomb curvatures at zero displacement
is the spin-density integral of the polarized signed molecular pair sum. -/
theorem closedFragmentTranslationCoulombExpectation_radial_polarization
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r)
    (c : ι → Spatial) (a b : ι) (e : Spatial) (u : sobolevGraphClosure m.electrons) :
    let p := Pi.single a e
    let q := Pi.single b e
    let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
    let K (x : Positions m.electrons) :=
      ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
        moleculeCoulombPairCharge m m.electrons i j *
          fragmentTranslationMixedRadialPair r (c a) (c b) e
            (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x)
    iteratedDeriv 2 (E (p + q)) 0 - iteratedDeriv 2 (E (p - q)) 0 =
      4 * ∫ x, K x * spinMassDensity (fun s : Spins m.electrons => fun z => u.val (s, none) z) x := by
  intro p q E K
  let J := Fin m.nuclei ⊕ Fin m.electrons
  let P (i : J) := moleculeCoulombPosition m Y i
  let Q := moleculeCoulombPairCharge m m.electrons
  let M (i j : J) (x : Positions m.electrons) :=
    fragmentTranslationMixedRadialPair r (c a) (c b) e (P i x) (P j x)
  let S (h : ι → Spatial) (i j : J) (x : Positions m.electrons) :=
    fragmentTranslationCoulombPairCurvature r c 0 h (P i x) (P j x)
  let W (s : Spins m.electrons) (x : Positions m.electrons) := ‖u.val (s, none) x‖ ^ 2
  have hZero (C : ℝ) (hC : 0 < C) (h : ι → Spatial) :
      (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C 0 h := by
    simp only [fragmentTranslationAffineLineDomain, Set.mem_setOf_eq, zero_smul, add_zero, Pi.zero_apply,
      norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨C₁, hC₁, hPairs⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := ι)
  obtain ⟨C₂, hC₂, hCoulomb⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := ι)
  have hPair (h : ι → Spatial) (s : Spins m.electrons) (i j : J) :
      Integrable (fun x => S h i j x * W s x) := by
    simpa only [zero_smul, add_zero] using
      (hPairs r hr c 0 h m Y u s i j 0 (hZero C₁ hC₁ h)).2.1
  have hAlong (h : ι → Spatial) :
      iteratedDeriv 2 (E h) 0 = ∑ s : Spins m.electrons, ∑ i : J, ∑ j : J,
        Q i j * ∫ x, S h i j x * W s x := by
    simpa only [E, zero_add, zero_smul, add_zero, closedFragmentTranslationCoulombCurvature] using
      (hCoulomb r hr c 0 h m Y u 0 (hZero C₂ hC₂ h)).2.2
  have hPolarPoint (s : Spins m.electrons) (i j : J) (x : Positions m.electrons) :
      S (p + q) i j x * W s x - S (p - q) i j x * W s x = 4 * (M i j x * W s x) := by
    rw [← sub_mul, show S (p + q) i j x - S (p - q) i j x = 4 * M i j x from
      fragmentTranslationCoulombPairCurvature_radial_polarization r c a b e (P i x) (P j x), mul_assoc]
  have hIntegral (s : Spins m.electrons) (i j : J) :
      (∫ x, S (p + q) i j x * W s x) - (∫ x, S (p - q) i j x * W s x) =
        4 * ∫ x, M i j x * W s x := by
    rw [← integral_sub (hPair (p + q) s i j) (hPair (p - q) s i j)]
    simp_rw [hPolarPoint, integral_const_mul]
  have hM (s : Spins m.electrons) (i j : J) : Integrable (fun x => M i j x * W s x) := by
    have h := ((hPair (p + q) s i j).sub (hPair (p - q) s i j)).const_mul (4⁻¹ : ℝ)
    apply h.congr
    filter_upwards with x
    change 4⁻¹ * (S (p + q) i j x * W s x - S (p - q) i j x * W s x) = _
    rw [hPolarPoint, ← mul_assoc]
    norm_num
  have hTerm (s : Spins m.electrons) (i j : J) : Integrable (fun x => Q i j * (M i j x * W s x)) :=
    (hM s i j).const_mul _
  have hSum (s : Spins m.electrons) :
      (fun x => ∑ i : J, ∑ j : J, Q i j * (M i j x * W s x)) = fun x => K x * W s x := by
    funext x
    simp only [K, Finset.sum_mul, mul_assoc, J, P, Q, M]
  have hSpin (s : Spins m.electrons) : Integrable (fun x => K x * W s x) := by
    rw [← hSum s]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hTerm s i j
  have hPack (s : Spins m.electrons) :
      (∑ i : J, ∑ j : J, Q i j * ∫ x, M i j x * W s x) = ∫ x, K x * W s x := by
    rw [← hSum s, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hTerm s i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hTerm s i j)]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  rw [hAlong, hAlong, ← Finset.sum_sub_distrib]
  have hPackSpin :
      (∫ x, K x * spinMassDensity (fun s z => u.val (s, none) z) x) =
        ∑ s : Spins m.electrons, ∫ x, K x * W s x := by
    simp only [spinMassDensity, Finset.mul_sum]
    exact integral_finset_sum _ fun s _ => hSpin s
  rw [hPackSpin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_sub_distrib, ← hPack, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, hIntegral]
  ring

end Isomerization
