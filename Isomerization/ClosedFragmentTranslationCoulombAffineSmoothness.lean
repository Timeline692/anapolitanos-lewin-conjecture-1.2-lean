import Isomerization.ClosedFragmentTranslationCoulombAffineLine

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private theorem measurable_closedCoulombPosition (m : Molecule) (Y : Configuration m) {n : ℕ}
    (i : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y i) := by
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

set_option maxHeartbeats 2400000 in
/-- The second physical Coulomb derivative is continuous along each
locally small affine fragment displacement, for every closed state. -/
theorem exists_continuousOn_closedFragmentTranslationCoulombCurvature_affineLine :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : A → Spatial),
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      ContinuousOn (fun t : ℝ => closedFragmentTranslationCoulombCurvature m Y r c (y + t • h) h u)
        (fragmentTranslationAffineLineDomain r C y h) := by
  obtain ⟨C, hC, hBounds⟩ := exists_fragmentTranslationInvDistance_affineLine_kernel_bounds (A := A)
  refine ⟨C, hC, fun r hr c y h m Y u => ?_⟩
  unfold closedFragmentTranslationCoulombCurvature
  apply continuousOn_finset_sum
  intro s _
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  refine continuousOn_const.mul ?_
  let U := fragmentTranslationAffineLineDomain r C y h
  let p := moleculeCoulombPosition m Y i
  let q := moleculeCoulombPosition m Y j
  let W (x : Positions m.electrons) := ‖u.val (s, none) x‖ ^ 2
  let v (x : Positions m.electrons) := fragmentTranslationPairVelocity r c h (p x) (q x)
  let X (t : ℝ) (x : Positions m.electrons) := fragmentTranslationPairSeparation r c (y + t • h) (p x) (q x)
  let G (x : Positions m.electrons) := invDistance (p x) (q x) * W x
  let L := 32 * (C / r * ∑ a, ‖h a‖) ^ 2
  have hp : Measurable p := measurable_closedCoulombPosition m Y i
  have hq : Measurable q := measurable_closedCoulombPosition m Y j
  have hW : AEStronglyMeasurable W := (Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2
  have hG : Integrable G := closedCoulomb_pair_integrable m Y u s i j
  have hOff : Continuous (fragmentTranslationOffset r c h) :=
    continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
  have hVel : Measurable v := (hOff.measurable.comp hp).sub (hOff.measurable.comp hq)
  have hMeas (t : ℝ) : Measurable (fun x => radialCoulombForceFirst (v x) (X t x)) := by
    have hMap := (contDiff_fragmentTranslationMap r c (y + t • h)).continuous.measurable
    have hX : Measurable (X t) := (hMap.comp hp).sub (hMap.comp hq)
    have hI : Measurable (fun x => ⟪v x, X t x⟫_ℝ) := continuous_inner.measurable.comp (hVel.prodMk hX)
    have hPow (k : ℕ) : Measurable (fun x => ‖X t x‖ ^ (-(k : ℤ))) := by
      simp only [zpow_neg, zpow_natCast]
      exact (hX.norm.pow_const k).inv
    exact ((measurable_const.mul (hI.pow_const 2)).mul (hPow 5)).sub ((hVel.norm.pow_const 2).mul (hPow 3))
  have hBound (t : ℝ) (ht : t ∈ U) (x : Positions m.electrons) :
      (p x = q x ∨ X t x ≠ 0) ∧ ‖radialCoulombForceFirst (v x) (X t x)‖ ≤ L * invDistance (p x) (q x) := by
    have h := hBounds r hr c (y + t • h) h
      (show (∑ a, ‖(y + t • h) a‖) < r / (2 * C) from ht).le (p x) (q x)
    exact ⟨h.1, h.2.2.2⟩
  change ContinuousOn (fun t => ∫ x, radialCoulombForceFirst (v x) (X t x) * W x) U
  refine continuousOn_of_dominated (bound := fun x => L * G x)
    (fun t _ => (hMeas t).aestronglyMeasurable.mul hW) ?_ (hG.const_mul L) ?_
  · intro t ht
    exact Eventually.of_forall fun x => by
      change ‖radialCoulombForceFirst (v x) (X t x) * W x‖ ≤ L * (invDistance (p x) (q x) * W x)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u.val (s, none) x‖), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hBound t ht x).2 (sq_nonneg _)
  · exact Eventually.of_forall fun x t ht => by
      apply ContinuousAt.continuousWithinAt
      change ContinuousAt (fun t => radialCoulombForceFirst (v x) (X t x) * W x) t
      by_cases he : p x = q x
      · simpa [v, X, he, fragmentTranslationPairVelocity, fragmentTranslationPairSeparation,
          radialCoulombForceFirst] using (continuousAt_const (y := (0 : ℝ)) (x := t))
      have hX : Continuous (fun t => X t x) := by
        dsimp only [X]
        simp only [fragmentTranslationPairSeparation_affineLine]
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hI : ContinuousAt (fun t => ⟪v x, X t x⟫_ℝ) t := (continuous_const.inner hX).continuousAt
      have hPow (k : ℕ) : ContinuousAt (fun t => ‖X t x‖ ^ (-(k : ℤ))) t := by
        simp only [zpow_neg, zpow_natCast]
        exact (hX.norm.continuousAt.pow k).inv₀
          (pow_ne_zero _ (norm_ne_zero_iff.mpr ((hBound t ht x).1.resolve_left he)))
      unfold radialCoulombForceFirst
      exact (((continuousAt_const.mul (hI.pow 2)).mul (hPow 5)).sub
        (continuousAt_const.mul (hPow 3))).mul continuousAt_const

private theorem contDiffOn_two_of_affine_hasDerivAt_of_continuousOn {U : Set ℝ} (hU : IsOpen U)
    {f f₁ f₂ : ℝ → ℝ} (h₁ : ∀ t ∈ U, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ U, HasDerivAt f₁ (f₂ t) t) (hc : ContinuousOn f₂ U) : ContDiffOn ℝ 2 f U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun t ht => (h₁ t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun t ht => (h₁ t ht).deriv)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_zero.mpr hc).congr (fun t ht => (h₂ t ht).deriv)

/-- The actual closed-state Coulomb expectation is twice continuously
differentiable along each locally small affine fragment displacement. -/
theorem exists_contDiffOn_closedFragmentTranslationCoulombExpectation_affineLine :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : A → Spatial),
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (y + t • h) u)
        (fragmentTranslationAffineLineDomain r C y h) := by
  obtain ⟨C₁, hC₁, hDeriv⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hCont⟩ := exists_continuousOn_closedFragmentTranslationCoulombCurvature_affineLine (A := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y h m Y u => ?_⟩
  have hSub (D : ℝ) (hD : 0 < D) (hle : D ≤ C) :
      fragmentTranslationAffineLineDomain r C y h ⊆ fragmentTranslationAffineLineDomain r D y h := by
    intro t ht
    exact ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  exact contDiffOn_two_of_affine_hasDerivAt_of_continuousOn (isOpen_fragmentTranslationAffineLineDomain r C y h)
    (fun t ht => (hDeriv r hr c y h m Y u t (hSub C₁ hC₁ (le_max_left _ _) ht)).1)
    (fun t ht => (hDeriv r hr c y h m Y u t (hSub C₁ hC₁ (le_max_left _ _) ht)).2.1)
    ((hCont r hr c y h m Y u).mono (hSub C₂ hC₂ (le_max_right _ _)))

end Isomerization
