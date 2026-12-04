import Isomerization.ClosedCoulombPotentialIntegral
import Isomerization.FragmentTranslationCoulombBlockTrace
import Mathlib.Analysis.Calculus.ParametricIntegral

open Filter MeasureTheory Set Metric
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private def translatedPairSeparation (r : ℝ) (c y : A → Spatial) (t : ℝ) (z w : Spatial) : Spatial :=
  fragmentTranslationMap r c (fun a => t • y a) z - fragmentTranslationMap r c (fun a => t • y a) w

private def translatedPairVelocity (r : ℝ) (c y : A → Spatial) (z w : Spatial) : Spatial :=
  fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w

/-- The exact first parameter derivative of the transported pair. -/
def fragmentTranslationPairFirst (r : ℝ) (c y : A → Spatial) (t : ℝ) (z w : Spatial) : ℝ :=
  radialCoulombForce (translatedPairVelocity r c y z w) (translatedPairSeparation r c y t z w)

/-- The exact second parameter derivative of the transported pair. -/
def fragmentTranslationPairSecond (r : ℝ) (c y : A → Spatial) (t : ℝ) (z w : Spatial) : ℝ :=
  radialCoulombForceFirst (translatedPairVelocity r c y z w) (translatedPairSeparation r c y t z w)

private theorem translatedPairSeparation_eq (r : ℝ) (c y : A → Spatial) (t : ℝ) (z w : Spatial) :
    translatedPairSeparation r c y t z w = z - w + t • translatedPairVelocity r c y z w := by
  have h (x : Spatial) : fragmentTranslationMap r c (fun a => t • y a) x =
      x + t • fragmentTranslationOffset r c y x := by
    unfold fragmentTranslationMap fragmentTranslationOffset
    rw [Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => smul_comm (fragmentTranslationCutoff r (c a) x) t (y a)
  rw [translatedPairSeparation, h, h, translatedPairVelocity, smul_sub]
  abel

private theorem hasDerivAt_fragmentTranslationPair (r : ℝ) (c y : A → Spatial)
    (t : ℝ) (z w : Spatial) (h : z = w ∨ translatedPairSeparation r c y t z w ≠ 0) :
    HasDerivAt (fun s => fragmentTranslationInvDistance r c (fun a => s • y a) z w)
      (fragmentTranslationPairFirst r c y t z w) t ∧
    HasDerivAt (fun s => fragmentTranslationPairFirst r c y s z w)
      (fragmentTranslationPairSecond r c y t z w) t := by
  rcases h with rfl | h
  · constructor <;> simpa [fragmentTranslationInvDistance, invDistance, fragmentTranslationPairFirst,
      fragmentTranslationPairSecond, translatedPairVelocity, translatedPairSeparation, radialCoulombForce,
      radialCoulombForceFirst] using (hasDerivAt_const t (0 : ℝ))
  · refine ⟨hasDerivAt_fragmentTranslationInvDistance_parameter r c y z w (sub_ne_zero.mp h), ?_⟩
    simp only [fragmentTranslationPairFirst, fragmentTranslationPairSecond, translatedPairSeparation_eq]
    exact hasDerivAt_radialCoulombForce _ _ ((translatedPairSeparation_eq r c y t z w) ▸ h)

private theorem continuousAt_fragmentTranslationPairSecond (r : ℝ) (c y : A → Spatial)
    (t : ℝ) (z w : Spatial) (h : z = w ∨ translatedPairSeparation r c y t z w ≠ 0) :
    ContinuousAt (fun s => fragmentTranslationPairSecond r c y s z w) t := by
  rcases h with rfl | h
  · simpa [fragmentTranslationPairSecond, translatedPairVelocity, translatedPairSeparation,
      radialCoulombForceFirst] using (continuousAt_const (y := (0 : ℝ)) (x := t))
  let v := translatedPairVelocity r c y z w
  let P (s : ℝ) := z - w + s • v
  have hP : Continuous P := continuous_const.add (continuous_id.smul continuous_const)
  have hp₀ : P t ≠ 0 := by
    change z - w + t • translatedPairVelocity r c y z w ≠ 0
    rwa [← translatedPairSeparation_eq r c y t z w]
  have hNorm : ContinuousAt (fun s => ‖P s‖) t := hP.norm.continuousAt
  have hPow (k : ℕ) : ContinuousAt (fun s => ‖P s‖ ^ (-(k : ℤ))) t := by
    simp only [zpow_neg, zpow_natCast]
    exact (hNorm.pow k).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hp₀))
  have hInner : ContinuousAt (fun s => ⟪v, P s⟫_ℝ) t := (continuous_const.inner hP).continuousAt
  simp only [fragmentTranslationPairSecond, translatedPairSeparation_eq, radialCoulombForceFirst]
  exact ((continuousAt_const.mul (hInner.pow 2)).mul (hPow 5)).sub (continuousAt_const.mul (hPow 3))

private theorem measurable_fragmentTranslationPair (r : ℝ) (c y : A → Spatial) (t : ℝ)
    {X : Type*} [MeasurableSpace X] {z w : X → Spatial} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun x => fragmentTranslationInvDistance r c (fun a => t • y a) (z x) (w x)) ∧
    Measurable (fun x => fragmentTranslationPairFirst r c y t (z x) (w x)) ∧
    Measurable (fun x => fragmentTranslationPairSecond r c y t (z x) (w x)) := by
  let v (x : X) := translatedPairVelocity r c y (z x) (w x)
  let P (x : X) := translatedPairSeparation r c y t (z x) (w x)
  have hMap := (contDiff_fragmentTranslationMap r c (fun a => t • y a)).continuous.measurable
  have hP : Measurable P := (hMap.comp hz).sub (hMap.comp hw)
  have hOff : Continuous (fragmentTranslationOffset r c y) :=
    continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
  have hv : Measurable v := (hOff.measurable.comp hz).sub (hOff.measurable.comp hw)
  have hI : Measurable (fun x => ⟪v x, P x⟫_ℝ) := continuous_inner.measurable.comp (hv.prodMk hP)
  have hPow (k : ℕ) : Measurable (fun x => ‖P x‖ ^ (-(k : ℤ))) := by
    simp only [zpow_neg, zpow_natCast]
    exact (hP.norm.pow_const k).inv
  refine ⟨((hMap.comp hz).dist (hMap.comp hw)).inv, ?_, ?_⟩
  · exact hI.neg.mul (hPow 3)
  · exact ((measurable_const.mul (hI.pow_const 2)).mul (hPow 5)).sub
      ((hv.norm.pow_const 2).mul (hPow 3))

private theorem integrable_of_uniform_kernel_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F W G : X → ℝ} {C : ℝ}
    (hF : Measurable F) (hW : AEStronglyMeasurable W μ)
    (hG : Integrable (fun x => G x * ‖W x‖) μ)
    (hBound : ∀ x, ‖F x‖ ≤ C * G x) :
    Integrable (fun x => F x * W x) μ := by
  apply (hG.const_mul C).mono' (hF.aestronglyMeasurable.mul hW)
  exact Eventually.of_forall fun x => by
    change ‖F x * W x‖ ≤ C * (G x * ‖W x‖)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

/-- Pass one real parameter derivative through an integral on an open set. -/
theorem hasDerivAt_integral_on_open
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {F F' : ℝ → X → ℝ} {G : X → ℝ}
    (hMeas : ∀ s ∈ U, AEStronglyMeasurable (F s) μ) (hInt : Integrable (F t) μ)
    (hMeas' : AEStronglyMeasurable (F' t) μ) (hG : Integrable G μ)
    (hBound : ∀ x s, s ∈ U → ‖F' s x‖ ≤ G x)
    (hDeriv : ∀ x s, s ∈ U → HasDerivAt (fun v => F v x) (F' s x) s) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F' t x ∂μ) t := by
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU t ht
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ U := hU.mem_nhds ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := G) hε
    (hNear.mono hMeas) hInt hMeas'
    (Eventually.of_forall fun x s hs => hBound x s (hBall hs)) hG
    (Eventually.of_forall fun x s hs => hDeriv x s (hBall hs))).2

set_option maxHeartbeats 3200000 in
/-- The first and second derivatives pass through the electronic integral
against any weight with integrable reference Coulomb majorant. -/
theorem exists_fragmentTranslationPair_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
        {z w : X → Spatial} {W : X → ℝ},
        Measurable z → Measurable w → AEStronglyMeasurable W μ →
        Integrable (fun x => invDistance (z x) (w x) * ‖W x‖) μ →
        ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun s => ∫ x, fragmentTranslationInvDistance r c (fun a => s • y a) (z x) (w x) * W x ∂μ)
          (∫ x, fragmentTranslationPairFirst r c y t (z x) (w x) * W x ∂μ) t ∧
        HasDerivAt (fun s => ∫ x, fragmentTranslationPairFirst r c y s (z x) (w x) * W x ∂μ)
          (∫ x, fragmentTranslationPairSecond r c y t (z x) (w x) * W x ∂μ) t := by
  obtain ⟨C₀, hC₀, hInv⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := A)
  obtain ⟨C₁, hC₁, hD₁⟩ := exists_fragmentTranslationInvDistance_parameter_derivative_bound (A := A)
  obtain ⟨C₂, hC₂, hD₂⟩ := exists_fragmentTranslationInvDistance_parameter_second_derivative_bound (A := A)
  let C := max C₀ (max C₁ C₂)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun r hr c y hy X _ μ z w W hz hw hW hRef t ht => ?_⟩
  let U := Ioo (-1 : ℝ) 1
  let F (s : ℝ) (x : X) := fragmentTranslationInvDistance r c (fun a => s • y a) (z x) (w x)
  let F₁ (s : ℝ) (x : X) := fragmentTranslationPairFirst r c y s (z x) (w x)
  let F₂ (s : ℝ) (x : X) := fragmentTranslationPairSecond r c y s (z x) (w x)
  let G (x : X) := invDistance (z x) (w x)
  let L₁ := 4 * (C₁ / r * ∑ a, ‖y a‖)
  let L₂ := 32 * (C₂ / r * ∑ a, ‖y a‖) ^ 2
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hSmall₁ := hSmall C₁ hC₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hSmall₂ := hSmall C₂ hC₂ ((le_max_right _ _).trans (le_max_right _ _))
  have hAbs (s : ℝ) (hs : s ∈ U) : ‖s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hs.1.le, hs.2.le⟩
  have hAnti (s : ℝ) (hs : s ∈ U) (p q : Spatial) :
      dist p q ≤ 2 * dist (fragmentTranslationMap r c (fun a => s • y a) p)
        (fragmentTranslationMap r c (fun a => s • y a) q) := by
    have hSy : (∑ a, ‖s • y a‖) ≤ r / (2 * C₀) := by
      simp only [norm_smul, ← Finset.mul_sum]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => norm_nonneg (y a)) (hAbs s hs)).trans
        (hSmall C₀ hC₀ (le_max_left _ _))
    obtain ⟨H, hH, _, _, _, hL, _⟩ := hInv r hr c _ hSy
    rw [← hH]
    simpa only [H.symm_apply_apply, NNReal.coe_ofNat] using hL.dist_le_mul (H p) (H q)
  have hAway (s : ℝ) (hs : s ∈ U) (x : X) :
      z x = w x ∨ translatedPairSeparation r c y s (z x) (w x) ≠ 0 := by
    by_cases h : z x = w x
    · exact Or.inl h
    · right
      intro heq
      have hp := hAnti s hs (z x) (w x)
      have he : fragmentTranslationMap r c (fun a => s • y a) (z x) =
          fragmentTranslationMap r c (fun a => s • y a) (w x) := sub_eq_zero.mp heq
      rw [he, dist_self, mul_zero] at hp
      exact (not_le_of_gt (dist_pos.mpr h)) hp
  have hMeas (s : ℝ) : Measurable (F s) ∧ Measurable (F₁ s) ∧ Measurable (F₂ s) :=
    measurable_fragmentTranslationPair r c y s hz hw
  have hDeriv (s : ℝ) (hs : s ∈ U) (x : X) :=
    hasDerivAt_fragmentTranslationPair r c y s (z x) (w x) (hAway s hs x)
  have hB₀ (s : ℝ) (hs : s ∈ U) (x : X) : ‖F s x‖ ≤ 2 * G x := by
    have hF₀ : 0 ≤ F s x := inv_nonneg.mpr dist_nonneg
    rw [Real.norm_of_nonneg hF₀]
    exact fragmentTranslationInvDistance_le_reference r c _ (hAnti s hs) _ _
  have hB₁ (s : ℝ) (hs : s ∈ U) (x : X) : ‖F₁ s x‖ ≤ L₁ * G x := by
    by_cases h : z x = w x
    · simp [F₁, G, h, fragmentTranslationPairFirst, translatedPairVelocity, translatedPairSeparation,
        radialCoulombForce, invDistance]
    · change ‖fragmentTranslationPairFirst r c y s (z x) (w x)‖ ≤ _
      rw [← (hDeriv s hs x).1.deriv, Real.norm_eq_abs]
      exact hD₁ r hr c y hSmall₁ s (hAbs s hs) _ _ h
  have hB₂ (s : ℝ) (hs : s ∈ U) (x : X) : ‖F₂ s x‖ ≤ L₂ * G x := by
    by_cases h : z x = w x
    · simp [F₂, G, h, fragmentTranslationPairSecond, translatedPairVelocity, translatedPairSeparation,
        radialCoulombForceFirst, invDistance]
    · have hp := iteratedDeriv_two_fragmentTranslationInvDistance_parameter r c y (z x) (w x)
        (sub_ne_zero.mp ((hAway s hs x).resolve_left h))
      change iteratedDeriv 2 (fun t => fragmentTranslationInvDistance r c (fun a => t • y a) (z x) (w x)) s =
        F₂ s x at hp
      rw [← hp, Real.norm_eq_abs]
      exact hD₂ r hr c y hSmall₂ s (hAbs s hs) _ _ h
  have hWeighted (K : ℝ → X → ℝ) (D : ℝ) (hMk : ∀ s, Measurable (K s))
      (hBk : ∀ s, s ∈ U → ∀ x, ‖K s x‖ ≤ D * G x) (s : ℝ) (hs : s ∈ U) :
      Integrable (fun x => K s x * W x) μ :=
    integrable_of_uniform_kernel_bound (hMk s) hW hRef (hBk s hs)
  have h₀ := hWeighted F 2 (fun s => (hMeas s).1) hB₀ t ht
  have h₁ := hWeighted F₁ L₁ (fun s => (hMeas s).2.1) hB₁ t ht
  refine ⟨?_, ?_⟩
  · apply hasDerivAt_integral_on_open (U := U) isOpen_Ioo ht
      (fun s _ => (hMeas s).1.aestronglyMeasurable.mul hW) h₀
      ((hMeas t).2.1.aestronglyMeasurable.mul hW) (hRef.const_mul L₁)
    · intro x s hs
      change ‖F₁ s x * W x‖ ≤ L₁ * (G x * ‖W x‖)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB₁ s hs x) (norm_nonneg _)
    · exact fun x s hs => (hDeriv s hs x).1.mul_const (W x)
  · apply hasDerivAt_integral_on_open (U := U) isOpen_Ioo ht
      (fun s _ => (hMeas s).2.1.aestronglyMeasurable.mul hW) h₁
      ((hMeas t).2.2.aestronglyMeasurable.mul hW) (hRef.const_mul L₂)
    · intro x s hs
      change ‖F₂ s x * W x‖ ≤ L₂ * (G x * ‖W x‖)
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB₂ s hs x) (norm_nonneg _)
    · exact fun x s hs => (hDeriv s hs x).2.mul_const (W x)

end Isomerization
