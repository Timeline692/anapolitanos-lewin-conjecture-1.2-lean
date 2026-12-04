import Isomerization.CoreTranslationBound
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

/-- Regularizing the squared modulus in the denominator preserves the
limiting force contribution on the support of every translated overlap. -/
theorem tendsto_integral_mul_regularized_sq_ratio
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b d K : X → ℝ) (hb : Measurable b) (hd : Measurable d) (hK : Measurable K)
    (hSupport : ∀ᵐ x ∂μ, b x = 0 → d x = 0)
    (hIntegrable : Integrable (fun x => |K x| * d x ^ 2) μ) :
    Tendsto (fun ε : ℝ => ∫ x, K x * d x ^ 2 * (b x ^ 2 / (b x ^ 2 + ε)) ∂μ)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (∫ x, K x * d x ^ 2 ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => |K x| * d x ^ 2) ?_ ?_ hIntegrable ?_
  · exact Eventually.of_forall fun ε =>
      ((hK.mul (hd.pow_const 2)).mul
        ((hb.pow_const 2).div ((hb.pow_const 2).add measurable_const))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Set.Ioi 0)] with ε hε
    have hεPos : 0 < ε := hε
    exact Eventually.of_forall fun x => by
      have hDen := add_pos_of_nonneg_of_pos (sq_nonneg (b x)) hεPos
      have hRatio₀ : 0 ≤ b x ^ 2 / (b x ^ 2 + ε) := div_nonneg (sq_nonneg _) hDen.le
      have hRatio₁ : b x ^ 2 / (b x ^ 2 + ε) ≤ 1 :=
        (div_le_one hDen).2 (le_add_of_nonneg_right hεPos.le)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (d x)),
        abs_of_nonneg hRatio₀]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hRatio₁
  · filter_upwards [hSupport] with x hx
    by_cases h : b x = 0
    · simp [h, hx h]
    · have hId : Tendsto (fun ε : ℝ => ε) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := nhdsWithin_le_nhds
      have hDen : Tendsto (fun ε : ℝ => b x ^ 2 + ε) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (b x ^ 2)) := by
        simpa only [add_zero] using tendsto_const_nhds.add hId
      have hQ : Tendsto (fun ε : ℝ => b x ^ 2 / (b x ^ 2 + ε))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (b x ^ 2 / b x ^ 2)) :=
        tendsto_const_nhds.div hDen (pow_ne_zero 2 h)
      simpa only [div_self (pow_ne_zero 2 h), mul_one] using
        (tendsto_const_nhds.mul hQ :
          Tendsto (fun ε : ℝ => K x * d x ^ 2 * (b x ^ 2 / (b x ^ 2 + ε)))
            (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (K x * d x ^ 2 * (b x ^ 2 / b x ^ 2))))

/-- Passing to the regularization limit and changing variables in each
signed translate puts the finite difference on the force function. -/
theorem tendsto_finiteTranslate_force_pairing {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) (b d K : Positions n → ℝ)
    (hb : Measurable b) (hd : Measurable d) (hK : Measurable K)
    (hSupport : ∀ s ∈ T, ∀ᵐ x ∂volume, b x = 0 → d (x - s) = 0)
    (hIntegrable : ∀ s ∈ T, Integrable (fun x => |K x| * d (x - s) ^ 2)) :
    Tendsto (fun ε : ℝ => ∑ s ∈ T, σ s *
      ∫ x, K x * d (x - s) ^ 2 * (b x ^ 2 / (b x ^ 2 + ε)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (∫ x, d x ^ 2 * ∑ s ∈ T, σ s * K (x + s))) := by
  have hSigned (s : Positions n) (hs : s ∈ T) : Integrable (fun x => K x * d (x - s) ^ 2) :=
    (hIntegrable s hs).mono' ((hK.mul ((hd.comp (measurable_id.sub measurable_const)).pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (d (x - s)))])
  have hShift (s : Positions n) (hs : s ∈ T) : Integrable (fun x => d x ^ 2 * (σ s * K (x + s))) := by
    refine (((measurePreserving_add_right volume s).integrable_comp_of_integrable
      (hSigned s hs)).const_mul (σ s)).congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, add_sub_cancel_right]
    ring
  have hLimit := tendsto_finset_sum T (fun s hs =>
    (tendsto_integral_mul_regularized_sq_ratio b (fun x => d (x - s)) K hb
      (hd.comp (measurable_id.sub measurable_const)) hK (hSupport s hs) (hIntegrable s hs)).const_mul (σ s))
  have hEq :
      (∑ s ∈ T, σ s * ∫ x, K x * d (x - s) ^ 2) =
        ∫ x, d x ^ 2 * ∑ s ∈ T, σ s * K (x + s) := by
    simp only [Finset.mul_sum]
    rw [integral_finset_sum _ (fun s hs => hShift s hs)]
    apply Finset.sum_congr rfl
    intro s _
    rw [← integral_const_mul]
    have hTranslate := integral_add_right_eq_self (μ := (volume : Measure (Positions n)))
      (fun x : Positions n => σ s * (K x * d (x - s) ^ 2)) s
    rw [← hTranslate]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change σ s * (K (x + s) * d (x + s - s) ^ 2) = d x ^ 2 * (σ s * K (x + s))
      rw [add_sub_cancel_right]
      ring
  exact hEq ▸ hLimit

/-- A zero-sum sign pattern makes the normalization term tend to zero.
The centered limit is the same signed difference of the force. -/
theorem tendsto_finiteTranslate_centered_force_pairing {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) (b d K : Positions n → ℝ)
    (hb : Measurable b) (hd : Measurable d) (hK : Measurable K)
    (hSupport : ∀ s ∈ T, ∀ᵐ x ∂volume, b x = 0 → d (x - s) = 0)
    (hIntegrable : ∀ s ∈ T, Integrable (fun x => |K x| * d (x - s) ^ 2))
    (hMass : ∀ s ∈ T, Integrable (fun x => d (x - s) ^ 2))
    (hCancel : ∑ s ∈ T, σ s = 0) (center : ℝ) :
    Tendsto (fun ε : ℝ =>
      (∑ s ∈ T, σ s * ∫ x, K x * d (x - s) ^ 2 * (b x ^ 2 / (b x ^ 2 + ε))) -
      center * (∑ s ∈ T, σ s * ∫ x, d (x - s) ^ 2 * (b x ^ 2 / (b x ^ 2 + ε))))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (∫ x, d x ^ 2 * ∑ s ∈ T, σ s * K (x + s))) := by
  have hForce := tendsto_finiteTranslate_force_pairing T σ b d K hb hd hK hSupport hIntegrable
  have hMean := tendsto_finiteTranslate_force_pairing T σ b d (fun _ => 1) hb hd measurable_const
    hSupport (fun s hs => by simpa only [abs_one, one_mul] using hMass s hs)
  simp only [one_mul, mul_one, hCancel, mul_zero, integral_zero] at hMean
  simpa only [mul_zero, sub_zero] using hForce.sub (hMean.const_mul center)

end Isomerization
