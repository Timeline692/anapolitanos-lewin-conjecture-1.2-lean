import Isomerization.ProductL2CoefficientFubini

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

variable {T X : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace X]
  {μ : Measure X} [SFinite μ]

/-- Decompose a product-measure integral over finitely many spin labels. -/
theorem integral_count_prod_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : T × X → E} (hf : Integrable f (Measure.count.prod μ)) :
    (∫ y, f y ∂Measure.count.prod μ) = ∑ t, ∫ x, f (t, x) ∂μ := by
  rw [integral_prod _ hf, integral_count]

omit [MeasurableSingletonClass T] in
/-- Integrability on a joint spin and position space implies integrability
at every fixed spin. -/
theorem integrable_count_prod_slice {E : Type*} [NormedAddCommGroup E] {f : T × X → E}
    (hf : Integrable f (Measure.count.prod μ)) (t : T) : Integrable (fun x => f (t, x)) μ :=
  (Measure.ae_count_iff.mp hf.prod_right_ae) t

omit [Fintype T] [MeasurableSingletonClass T] in
theorem ae_count_prod_slice {p : T × X → Prop} (hp : ∀ᵐ z ∂Measure.count.prod μ, p z) (t : T) :
    ∀ᵐ x ∂μ, p (t, x) :=
  (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hp)) t

/-- Integrating a family of slice projection-gap estimates gives an estimate
in terms of the joint squared norms of its partial coefficients. -/
theorem productSliceGap_of_ae_coefficients {ι : Type*} [Fintype ι]
    (coeff : ι → Lp ℂ 2 (Measure.count.prod μ)) (m e : T → X → ℝ)
    (hm : ∀ t, Integrable (m t) μ) (he : ∀ t, Integrable (e t) μ)
    {g M : ℝ} (hM : (∑ t, ∫ x, m t x ∂μ) = M)
    (hpoint : ∀ t, ∀ᵐ x ∂μ, g * (m t x - ∑ i, ‖coeff i (t, x)‖ ^ 2) ≤ e t x) :
    g * (M - ∑ i, ‖coeff i‖ ^ 2) ≤ ∑ t, ∫ x, e t x ∂μ := by
  have hc (t : T) (i : ι) : Integrable (fun x => ‖coeff i (t, x)‖ ^ 2) μ :=
    integrable_count_prod_slice (squaredNorm_Lp_integrable (coeff i)) t
  have hcoeff (i : ι) : ‖coeff i‖ ^ 2 = ∑ t, ∫ x, ‖coeff i (t, x)‖ ^ 2 ∂μ := by
    rw [norm_sq_Lp_eq_integral, integral_count_prod_eq_sum (squaredNorm_Lp_integrable (coeff i))]
  have hle (t : T) :
      g * ((∫ x, m t x ∂μ) - ∑ i, ∫ x, ‖coeff i (t, x)‖ ^ 2 ∂μ) ≤ ∫ x, e t x ∂μ := by
    rw [← integral_finset_sum _ (fun i _ => hc t i),
      ← integral_sub (hm t) (integrable_finset_sum _ fun i _ => hc t i), ← integral_const_mul]
    exact integral_mono_ae (((hm t).sub (integrable_finset_sum _ fun i _ => hc t i)).const_mul g)
      (he t) (hpoint t)
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hle t
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm (f := fun t i =>
    ∫ x, ‖coeff i (t, x)‖ ^ 2 ∂μ), hM] at hSum
  simpa only [← hcoeff] using hSum

end Isomerization
