import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- Any spatial unit vector can be placed at a prescribed index of an
orthonormal basis. -/
theorem exists_spatial_orthonormalBasis_apply_eq
    (e : Spatial) (he : ‖e‖ = 1) (k₀ : Fin 3) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Spatial, B k₀ = e := by
  let s : Set (Fin 3) := {k₀}
  let v : Fin 3 → Spatial := fun _ => e
  have hO : Orthonormal ℝ (s.restrict v) := by
    refine ⟨fun _ => he, ?_⟩
    intro i j hij
    have hi : i.val = k₀ := i.property
    have hj : j.val = k₀ := j.property
    exact (hij (Subtype.ext (hi.trans hj.symm))).elim
  have hDim : Module.finrank ℝ Spatial = Fintype.card (Fin 3) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨B, hB⟩ := hO.exists_orthonormalBasis_extension_of_card_eq hDim
  exact ⟨B, hB k₀ rfl⟩

private theorem sum_radialCoulombForceFirst_orthonormalBasis
    (B : OrthonormalBasis (Fin 3) ℝ Spatial) (x : Spatial) :
    ∑ k : Fin 3, radialCoulombForceFirst (B k) x = 0 := by
  by_cases hx : x = 0
  · norm_num [hx, radialCoulombForceFirst]
  · simp only [radialCoulombForceFirst, B.norm_eq_one, one_pow, one_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, B.sum_sq_inner_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zpow_neg]
    field_simp [norm_ne_zero_iff.mpr hx]
    norm_num

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem fragmentTranslationOffset_rotatedBlock
    (r : ℝ) (c : A → Spatial) (a : A) (e z : Spatial) :
    fragmentTranslationOffset r c (Pi.single a e) z = fragmentTranslationCutoff r (c a) z • e := by
  unfold fragmentTranslationOffset
  rw [Finset.sum_eq_single a, Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · simp

/-- The kernel Coulomb curvature trace vanishes separately in each
fragment block and in every spatial orthonormal basis. -/
theorem sum_fragmentTranslationCoulombPairCurvature_orthonormalBlock
    (r : ℝ) (c q : A → Spatial) (a : A) (B : OrthonormalBasis (Fin 3) ℝ Spatial) (z w : Spatial) :
    ∑ k : Fin 3, fragmentTranslationCoulombPairCurvature r c q (Pi.single a (B k)) z w = 0 := by
  let d := fragmentTranslationCutoff r (c a) z - fragmentTranslationCutoff r (c a) w
  let x := fragmentTranslationPairSeparation r c q z w
  have hv (k : Fin 3) : fragmentTranslationPairVelocity r c (Pi.single a (B k)) z w = d • B k := by
    rw [fragmentTranslationPairVelocity, fragmentTranslationOffset_rotatedBlock,
      fragmentTranslationOffset_rotatedBlock, sub_smul]
  have hk (k : Fin 3) : fragmentTranslationCoulombPairCurvature r c q (Pi.single a (B k)) z w =
      d ^ 2 * radialCoulombForceFirst (B k) x := by
    change radialCoulombForceFirst (fragmentTranslationPairVelocity r c (Pi.single a (B k)) z w) x = _
    simp only [hv, radialCoulombForceFirst, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  simp only [hk, ← Finset.mul_sum, sum_radialCoulombForceFirst_orthonormalBasis, mul_zero]

set_option maxHeartbeats 2500000 in
/-- On a sufficiently small affine displacement, the exact Coulomb
expectation has zero second-derivative trace within each fragment block. -/
theorem exists_sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalBlockTrace :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c q : A → Spatial), (∑ a, ‖q a‖) < r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons)
        (a : A) (B : OrthonormalBasis (Fin 3) ℝ Spatial),
      ∑ k : Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (q + t • (Pi.single a (B k) : A → Spatial)) u) 0 = 0 := by
  obtain ⟨C₁, hC₁, hFull⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hPair⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c q hq m Y u a B => ?_⟩
  let h (k : Fin 3) : A → Spatial := Pi.single a (B k)
  let P := moleculeCoulombPosition m Y (n := m.electrons)
  let Q := moleculeCoulombPairCharge m m.electrons
  let K (k : Fin 3) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons)
      (x : Positions m.electrons) :=
    fragmentTranslationCoulombPairCurvature r c q (h k) (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  have hMem (D : ℝ) (hD : 0 < D) (hle : D ≤ C) (k : Fin 3) :
      (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r D q (h k) := by
    change (∑ j, ‖(q + (0 : ℝ) • h k) j‖) < r / (2 * D)
    simpa only [zero_smul, add_zero] using hq.trans_le
      (div_le_div_of_nonneg_left hr.le (by positivity) (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hInt (k : Fin 3) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (K k s i j) := by
    have hK := (hPair r hr c q (h k) m Y u s i j 0 (hMem C₂ hC₂ (le_max_right _ _) k)).2.1
    simpa only [zero_smul, add_zero] using hK
  have hAxis (k : Fin 3) :
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (q + t • h k) u) 0 = ∑ s, ∑ i, ∑ j, Q i j * ∫ x, K k s i j x := by
    have hD := (hFull r hr c q (h k) m Y u 0 (hMem C₁ hC₁ (le_max_left _ _) k)).2.2
    simpa only [zero_smul, add_zero, closedFragmentTranslationCoulombCurvature, Q, P, K] using hD
  change (∑ k, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
    (q + t • h k) u) 0) = 0
  simp only [hAxis]
  have hComm : (∑ k, ∑ s, ∑ i, ∑ j, Q i j * ∫ x, K k s i j x) =
      ∑ s, ∑ i, ∑ j, ∑ k, Q i j * ∫ x, K k s i j x := by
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
  rw [← Finset.mul_sum, ← integral_finset_sum _ fun k _ => hInt k s i j]
  have hZero (x : Positions m.electrons) : (∑ k, K k s i j x) = 0 := by
    dsimp only [K, h]
    rw [← Finset.sum_mul, sum_fragmentTranslationCoulombPairCurvature_orthonormalBlock, zero_mul]
  simp only [hZero, integral_zero, mul_zero]

/-- The exact second-derivative trace at zero within a single translated
fragment is zero in an arbitrary spatial orthonormal basis. -/
theorem sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalBlockTrace
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : A → Spatial)
    (u : sobolevGraphClosure m.electrons) (a : A) (B : OrthonormalBasis (Fin 3) ℝ Spatial) :
    ∑ k : Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
      (t • (Pi.single a (B k) : A → Spatial)) u) 0 = 0 := by
  obtain ⟨C, hC, hTrace⟩ :=
    exists_sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalBlockTrace (A := A)
  have hSmall : (∑ a : A, ‖(0 : A → Spatial) a‖) < r / (2 * C) := by simp; positivity
  simpa only [zero_add] using hTrace r hr c 0 hSmall m Y u a B

/-- The total Coulomb curvature trace at zero is zero when all fragments
use an arbitrary common spatial orthonormal basis. -/
theorem sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalTrace
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : A → Spatial)
    (u : sobolevGraphClosure m.electrons) (B : OrthonormalBasis (Fin 3) ℝ Spatial) :
    ∑ j : A × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
      (t • (Pi.single j.1 (B j.2) : A → Spatial)) u) 0 = 0 := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun a _ =>
    sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalBlockTrace m Y r hr c u a B

end Isomerization
