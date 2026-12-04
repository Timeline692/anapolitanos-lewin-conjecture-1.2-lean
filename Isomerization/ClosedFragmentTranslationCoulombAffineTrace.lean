import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private theorem fragmentBlockDisplacement_on_affineLine (v w : FragmentDisplacements A) (t : ℝ) :
    fragmentBlockDisplacement (v + t • w) = fragmentBlockDisplacement v + t • fragmentBlockDisplacement w := by
  funext a
  ext k
  rfl

private theorem sum_fragmentTranslationCoulombPairCurvature_blocks
    (r : ℝ) (c : A → Spatial) (v : FragmentDisplacements A) (z w : Spatial)
    (hSafe : z = w ∨ fragmentTranslationPairSeparation r c (fragmentBlockDisplacement v) z w ≠ 0) :
    ∑ a : A × Fin 3, fragmentTranslationCoulombPairCurvature r c (fragmentBlockDisplacement v)
      (fragmentBlockDisplacement (EuclideanSpace.basisFun (A × Fin 3) ℝ a)) z w = 0 := by
  rcases hSafe with rfl | hSafe
  · simp [fragmentTranslationCoulombPairCurvature, fragmentTranslationPairVelocity,
      fragmentTranslationPairSeparation, radialCoulombForceFirst]
  let q := fragmentBlockDisplacement v
  let b := EuclideanSpace.basisFun (A × Fin 3) ℝ
  have hAxis (a : A × Fin 3) :
      iteratedDeriv 2 (fun t : ℝ => fragmentTranslationInvDistance r c
        (fragmentBlockDisplacement (v + t • b a)) z w) 0 =
      fragmentTranslationCoulombPairCurvature r c q (fragmentBlockDisplacement (b a)) z w := by
    let h := fragmentBlockDisplacement (b a)
    have hAway : z = w ∨ fragmentTranslationPairSeparation r c (q + (0 : ℝ) • h) z w ≠ 0 :=
      by simpa only [zero_smul, add_zero] using Or.inr hSafe
    simp only [fragmentBlockDisplacement_on_affineLine]
    simpa only [zero_smul, add_zero, fragmentTranslationCoulombPairCurvature] using
      iteratedDeriv_two_fragmentTranslationInvDistance_affineLine r c q h z w 0 hAway
  have hTrace := sum_iteratedDeriv_two_fragmentTranslationInvDistance_blocks r c v z w
    (sub_ne_zero.mp hSafe)
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ hTrace
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => (hAxis (a, k)).symm

set_option maxHeartbeats 3000000 in
/-- At every sufficiently small base displacement the sum of actual Coulomb
second derivatives in the physical fragment coordinate axes vanishes. -/
theorem exists_sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_affineTrace :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c : A → Spatial) (v : FragmentDisplacements A),
      (∑ a, ‖fragmentBlockDisplacement v a‖) < r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      ∑ a : A × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (v + t • EuclideanSpace.basisFun (A × Fin 3) ℝ a)) u) 0 = 0 := by
  obtain ⟨C₁, hC₁, hFull⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hPair⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := A)
  obtain ⟨C₃, hC₃, hBounds⟩ := exists_fragmentTranslationInvDistance_affineLine_kernel_bounds (A := A)
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c v hv m Y u => ?_⟩
  let q := fragmentBlockDisplacement v
  let b := EuclideanSpace.basisFun (A × Fin 3) ℝ
  let h (a : A × Fin 3) := fragmentBlockDisplacement (b a)
  let P := moleculeCoulombPosition m Y (n := m.electrons)
  let Q := moleculeCoulombPairCharge m m.electrons
  let K (a : A × Fin 3) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons)
      (x : Positions m.electrons) :=
    fragmentTranslationCoulombPairCurvature r c q (h a) (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖q a‖) < r / (2 * D) :=
    hv.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hMem (D : ℝ) (hD : 0 < D) (hle : D ≤ C) (a : A × Fin 3) :
      (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r D q (h a) := by
    change (∑ i, ‖(q + (0 : ℝ) • h a) i‖) < r / (2 * D)
    simpa only [zero_smul, add_zero] using hSmall D hD hle
  have hInt (a : A × Fin 3) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (K a s i j) := by
    have hK := (hPair r hr c q (h a) m Y u s i j 0
      (hMem C₂ hC₂ ((le_max_left _ _).trans (le_max_right _ _)) a)).2.1
    simpa only [zero_smul, add_zero] using hK
  have hAxis (a : A × Fin 3) :
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (v + t • b a)) u) 0 =
      ∑ s, ∑ i, ∑ j, Q i j * ∫ x, K a s i j x := by
    have hD := (hFull r hr c q (h a) m Y u 0 (hMem C₁ hC₁ (le_max_left _ _) a)).2.2
    simpa only [fragmentBlockDisplacement_on_affineLine, zero_smul, add_zero,
      closedFragmentTranslationCoulombCurvature, Q, P, K] using hD
  have hAxisSum := Finset.sum_congr (rfl : (Finset.univ : Finset (A × Fin 3)) = Finset.univ) fun a _ => hAxis a
  change (∑ a, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
    (fragmentBlockDisplacement (v + t • b a)) u) 0) = 0
  rw [hAxisSum]
  have hComm : (∑ a, ∑ s, ∑ i, ∑ j, Q i j * ∫ x, K a s i j x) =
      ∑ s, ∑ i, ∑ j, ∑ a, Q i j * ∫ x, K a s i j x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hComm]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum, ← integral_finset_sum _ fun a _ => hInt a s i j]
  have hZero (x : Positions m.electrons) : (∑ a, K a s i j x) = 0 := by
    have hSafe := (hBounds r hr c q 0 (hSmall C₃ hC₃ ((le_max_right _ _).trans
      (le_max_right _ _))).le (P i x) (P j x)).1
    dsimp only [K, h, b, q]
    rw [← Finset.sum_mul, sum_fragmentTranslationCoulombPairCurvature_blocks r c v _ _ hSafe, zero_mul]
  simp only [hZero, integral_zero, mul_zero]

end Isomerization
