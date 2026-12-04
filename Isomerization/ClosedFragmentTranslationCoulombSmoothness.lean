import Isomerization.ClosedFragmentTranslationCoulombTrace

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private theorem continuousOn_integral_fragmentTranslationPairSecond :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
        {z w : X → Spatial} {W : X → ℝ},
        Measurable z → Measurable w → AEStronglyMeasurable W μ →
        Integrable (fun x => invDistance (z x) (w x) * ‖W x‖) μ →
        ContinuousOn (fun t => ∫ x, fragmentTranslationPairSecond r c y t (z x) (w x) * W x ∂μ)
          (Ioo (-1 : ℝ) 1) := by
  obtain ⟨C₁, hC₁, hBound⟩ := exists_fragmentTranslationInvDistance_parameter_second_derivative_bound (A := A)
  obtain ⟨C₂, hC₂, hInv⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy X _ μ z w W hz hw hW hRef => ?_⟩
  let U := Ioo (-1 : ℝ) 1
  let v (x : X) := fragmentTranslationOffset r c y (z x) - fragmentTranslationOffset r c y (w x)
  let P (t : ℝ) (x : X) := fragmentTranslationMap r c (fun a => t • y a) (z x) -
    fragmentTranslationMap r c (fun a => t • y a) (w x)
  let L := 32 * (C₁ / r * ∑ a, ‖y a‖) ^ 2
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hNorm (t : ℝ) (ht : t ∈ U) : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨ht.1.le, ht.2.le⟩
  have hAway (t : ℝ) (ht : t ∈ U) (x : X) (hne : z x ≠ w x) : P t x ≠ 0 := by
    have hTy : (∑ a, ‖t • y a‖) ≤ r / (2 * C₂) := by
      simp only [norm_smul, ← Finset.mul_sum]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => norm_nonneg (y a)) (hNorm t ht)).trans
        (hSmall C₂ hC₂ (le_max_right _ _))
    obtain ⟨H, hH, _, _, _, _, _⟩ := hInv r hr c _ hTy
    intro h
    exact hne (H.injective (by simpa only [hH] using sub_eq_zero.mp h))
  have hOffset : Continuous (fragmentTranslationOffset r c y) :=
    continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
  have hv : Measurable v := (hOffset.measurable.comp hz).sub (hOffset.measurable.comp hw)
  have hMeas (t : ℝ) : Measurable (fun x => fragmentTranslationPairSecond r c y t (z x) (w x)) := by
    have hMap := (contDiff_fragmentTranslationMap r c (fun a => t • y a)).continuous.measurable
    have hP : Measurable (P t) := (hMap.comp hz).sub (hMap.comp hw)
    have hI : Measurable (fun x => ⟪v x, P t x⟫_ℝ) := continuous_inner.measurable.comp (hv.prodMk hP)
    have hPow (k : ℕ) : Measurable (fun x => ‖P t x‖ ^ (-(k : ℤ))) := by
      simp only [zpow_neg, zpow_natCast]
      exact (hP.norm.pow_const k).inv
    change Measurable (fun x => radialCoulombForceFirst (v x) (P t x))
    exact ((measurable_const.mul (hI.pow_const 2)).mul (hPow 5)).sub ((hv.norm.pow_const 2).mul (hPow 3))
  refine continuousOn_of_dominated (bound := fun x => L * (invDistance (z x) (w x) * ‖W x‖))
    (fun t _ => (hMeas t).aestronglyMeasurable.mul hW) ?_ (hRef.const_mul L) ?_
  · intro t ht
    exact Eventually.of_forall fun x => by
      have hK : ‖fragmentTranslationPairSecond r c y t (z x) (w x)‖ ≤
          L * invDistance (z x) (w x) := by
        by_cases he : z x = w x
        · change ‖radialCoulombForceFirst (v x) (P t x)‖ ≤ _
          simp [v, P, he, radialCoulombForceFirst, invDistance]
        · have hEq := iteratedDeriv_two_fragmentTranslationInvDistance_parameter r c y (z x) (w x)
            (sub_ne_zero.mp (hAway t ht x he))
          change iteratedDeriv 2 _ t = fragmentTranslationPairSecond r c y t (z x) (w x) at hEq
          rw [← hEq, Real.norm_eq_abs]
          exact hBound r hr c y (hSmall C₁ hC₁ (le_max_left _ _)) t (hNorm t ht) _ _ he
      change ‖fragmentTranslationPairSecond r c y t (z x) (w x) * W x‖ ≤
        L * (invDistance (z x) (w x) * ‖W x‖)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  · exact Eventually.of_forall fun x t ht => by
      apply ContinuousAt.continuousWithinAt
      change ContinuousAt (fun s => radialCoulombForceFirst (v x) (P s x) * W x) t
      by_cases he : z x = w x
      · simpa [P, v, he, radialCoulombForceFirst] using
          (continuousAt_const (y := (0 : ℝ)) (x := t))
      have hP : Continuous (fun s => P s x) := by
        have hLine (p : Spatial) : Continuous (fun s : ℝ => fragmentTranslationMap r c (fun a => s • y a) p) := by
          unfold fragmentTranslationMap
          exact continuous_const.add (continuous_finset_sum _ fun a _ =>
            continuous_const.smul (continuous_id.smul continuous_const))
        exact (hLine (z x)).sub (hLine (w x))
      have hI : ContinuousAt (fun s => ⟪v x, P s x⟫_ℝ) t := (continuous_const.inner hP).continuousAt
      have hPow (k : ℕ) : ContinuousAt (fun s => ‖P s x‖ ^ (-(k : ℤ))) t := by
        simp only [zpow_neg, zpow_natCast]
        exact (hP.norm.continuousAt.pow k).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (hAway t ht x he)))
      unfold radialCoulombForceFirst
      exact (((continuousAt_const.mul (hI.pow 2)).mul (hPow 5)).sub
        (continuousAt_const.mul (hPow 3))).mul continuousAt_const

private theorem contDiffOn_two_of_hasDerivAt_of_continuousOn {U : Set ℝ} (hU : IsOpen U)
    {f f₁ f₂ : ℝ → ℝ} (h₁ : ∀ t ∈ U, HasDerivAt f (f₁ t) t)
    (h₂ : ∀ t ∈ U, HasDerivAt f₁ (f₂ t) t) (hc : ContinuousOn f₂ U) : ContDiffOn ℝ 2 f U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun t ht => (h₁ t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  refine ContDiffOn.congr ?_ (fun t ht => (h₁ t ht).deriv)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact (contDiffOn_zero.mpr hc).congr (fun t ht => (h₂ t ht).deriv)

/-- The actual transported Coulomb expectation of any closed state is
twice continuously differentiable along small fragment-translation lines. -/
theorem exists_contDiffOn_closedFragmentTranslationCoulombExpectation :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
        ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (fun a => t • y a) u)
          (Ioo (-1 : ℝ) 1) := by
  obtain ⟨C₁, hC₁, hDeriv⟩ := exists_closedFragmentTranslationCoulomb_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hCont⟩ := continuousOn_integral_fragmentTranslationPairSecond (A := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy m Y u => ?_⟩
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hD := hDeriv r hr c y (hSmall C₁ hC₁ (le_max_left _ _)) m Y u
  refine contDiffOn_two_of_hasDerivAt_of_continuousOn isOpen_Ioo
    (fun t ht => (hD t ht).1) (fun t ht => (hD t ht).2.1) ?_
  apply continuousOn_finset_sum
  intro s _
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  refine continuousOn_const.mul ?_
  have hPos (k : Fin m.nuclei ⊕ Fin m.electrons) : Measurable (moleculeCoulombPosition m Y k) := by
    cases k
    · exact measurable_const
    · exact measurable_pi_apply _
  have hW := (Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2
  have hRef := (closedCoulomb_pair_integrable m Y u s i j).congr
    (Eventually.of_forall fun x => congrArg (_ * ·) ((Real.norm_of_nonneg (sq_nonneg ‖u.val (s, none) x‖)).symm))
  exact hCont r hr c y (hSmall C₂ hC₂ (le_max_right _ _)) (hPos i) (hPos j) hW hRef

end Isomerization
