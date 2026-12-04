import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory Filter
open scoped Topology BigOperators

namespace Isomerization

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

/-- The integral of a left angular derivative is zero under the
left-invariant measure. Almost-everywhere differentiability permits a
Lipschitz clipped test. -/
theorem integral_leftAngularDerivative_eq_zero (ν : Measure G) [ν.IsMulLeftInvariant]
    (flow : ℝ → G) (f f' : G → ℝ) (hf : Integrable f ν)
    (hf' : AEStronglyMeasurable f' ν) {δ : ℝ} (hδ : 0 < δ)
    (bound : G → ℝ) (hBound : Integrable bound ν)
    (hLip : ∀ᵐ x ∂ν, LipschitzOnWith (Real.nnabs (bound x))
      (fun t => f (flow t * x)) (Metric.ball 0 δ))
    (hDiff : ∀ᵐ x ∂ν, HasDerivAt (fun t => f (flow t * x)) (f' x) 0) :
    Integrable f' ν ∧ (∫ x, f' x ∂ν) = 0 := by
  have hInt (t : ℝ) : Integrable (fun x => f (flow t * x)) ν :=
    hf.comp_mul_left (flow t)
  obtain ⟨hDerivInt, hDeriv⟩ := hasDerivAt_integral_of_dominated_loc_of_lip hδ
    (Eventually.of_forall fun t => (hInt t).aestronglyMeasurable) (hInt 0)
    hf' hLip hBound hDiff
  have hConst : (fun t : ℝ => ∫ x, f (flow t * x) ∂ν) = fun _ => ∫ x, f x ∂ν :=
    funext fun t => integral_mul_left_eq_self f (flow t)
  rw [hConst] at hDeriv
  exact ⟨hDerivInt, hDeriv.unique (hasDerivAt_const 0 _)⟩

/-- Directional integration by parts on a left-invariant group measure
using the product rule for a test whose angular derivative exists
almost everywhere. -/
theorem integral_leftAngularDerivative_mul_test (ν : Measure G) [ν.IsMulLeftInvariant]
    (flow : ℝ → G) (hFlow₀ : flow 0 = 1)
    (u du v dv : G → ℝ)
    (hProduct : Integrable (fun x => u x * v x) ν)
    (hIntegrable₂ : Integrable (fun x => du x * v x) ν)
    (hGradMeas : AEStronglyMeasurable (fun x => u x * dv x) ν)
    {δ : ℝ} (hδ : 0 < δ) (bound : G → ℝ) (hBound : Integrable bound ν)
    (hLip : ∀ᵐ x ∂ν, LipschitzOnWith (Real.nnabs (bound x))
      (fun t => u (flow t * x) * v (flow t * x)) (Metric.ball 0 δ))
    (hDu : ∀ᵐ x ∂ν, HasDerivAt (fun t => u (flow t * x)) (du x) 0)
    (hDv : ∀ᵐ x ∂ν, HasDerivAt (fun t => v (flow t * x)) (dv x) 0) :
    Integrable (fun x => u x * dv x) ν ∧
      (∫ x, u x * dv x ∂ν) = -(∫ x, du x * v x ∂ν) := by
  have hProdDeriv : ∀ᵐ x ∂ν,
      HasDerivAt (fun t => u (flow t * x) * v (flow t * x))
        (du x * v x + u x * dv x) 0 := by
    filter_upwards [hDu, hDv] with x hu hv
    simpa only [hFlow₀, one_mul] using hu.mul hv
  obtain ⟨hDerivativeInt, hZero⟩ := integral_leftAngularDerivative_eq_zero ν flow
    (fun x => u x * v x) (fun x => du x * v x + u x * dv x) hProduct
    (hIntegrable₂.aestronglyMeasurable.add hGradMeas) hδ bound hBound hLip hProdDeriv
  have hGradInt : Integrable (fun x => u x * dv x) ν := by
    have hEqual : (fun x => du x * v x + u x * dv x) - (fun x => du x * v x) =
        fun x => u x * dv x := by
      funext x
      change (du x * v x + u x * dv x) - du x * v x = u x * dv x
      exact add_sub_cancel_left _ _
    rw [← hEqual]
    exact hDerivativeInt.sub hIntegrable₂
  rw [integral_add hIntegrable₂ hGradInt] at hZero
  exact ⟨hGradInt, eq_neg_of_add_eq_zero_right hZero⟩

omit [Group G] [MeasurableMul G] in
/-- Sum the directional tests to obtain the weak eigenfunction equation
from the pointwise angular eigenvalue identity. -/
theorem integral_weighted_angular_eigenfunction_test
    {ι : Type*} [Fintype ι] (ν : Measure G) (eigenvalue : ℝ) (w : ι → ℝ)
    (f v : G → ℝ) (df d₂f dv : ι → G → ℝ)
    (hGradInt : ∀ k, Integrable (fun x => df k x * dv k x) ν)
    (hLapInt : ∀ k, Integrable (fun x => d₂f k x * v x) ν)
    (hParts : ∀ k, (∫ x, df k x * dv k x ∂ν) = -(∫ x, d₂f k x * v x ∂ν))
    (hEigen : ∀ x, (∑ k, w k * d₂f k x) = -eigenvalue * f x) :
    (∫ x, ∑ k, w k * (df k x * dv k x) ∂ν) = eigenvalue * ∫ x, f x * v x ∂ν := by
  have hSum (x : G) : (∑ k, w k * (d₂f k x * v x)) = -eigenvalue * (f x * v x) := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hEigen, mul_assoc]
  calc
    _ = ∑ k, w k * (∫ x, df k x * dv k x ∂ν) := by
      rw [integral_finset_sum _ (fun k _ => (hGradInt k).const_mul (w k))]
      simp only [integral_const_mul]
    _ = -(∑ k, w k * (∫ x, d₂f k x * v x ∂ν)) := by
      simp only [hParts, mul_neg, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ k, w k * (d₂f k x * v x) ∂ν) := by
      rw [integral_finset_sum _ (fun k _ => (hLapInt k).const_mul (w k))]
      simp only [integral_const_mul]
    _ = _ := by simp only [hSum, neg_mul, integral_neg, neg_neg, integral_const_mul]

end Isomerization
