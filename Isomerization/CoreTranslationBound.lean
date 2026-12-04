import Isomerization.CoulombLowerBound
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Jensen's inequality for the squared norm under a probability measure. -/
theorem norm_integral_sq_le_integral_norm_sq {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → E}
    (hg : Integrable g μ) (hgsq : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    ‖∫ x, g x ∂μ‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hj := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_id.pow 2).continuousOn isClosed_Ici
    (ae_of_all μ (fun x => show ‖g x‖ ∈ Ici (0 : ℝ) from norm_nonneg _)) hg.norm hgsq
  exact ((sq_le_sq₀ (norm_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))).mpr
    (norm_integral_le_integral_norm _)).trans hj

/-- Translation in any direction costs no more squared `L²` norm than the
squared directional derivative of the original function. -/
theorem integral_norm_sub_add_sq_le_directional (f : Positions n → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : Positions n) :
    (∫ x, ‖f (x + h) - f x‖ ^ 2) ≤ ∫ x, ‖fderiv ℝ f x h‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let D (x : Positions n) := fderiv ℝ f x h
  let g (t : ℝ) (x : Positions n) := D (x + t • h)
  have hD : Continuous D := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport D := hc.fderiv_apply ℝ h
  have hI : Integrable (fun x => ‖D x‖ ^ 2) :=
    (hD.norm.pow _).integrable_of_hasCompactSupport (hDc.norm.mono fun x => by simp)
  have htranslate (t : ℝ) : Integrable (fun x => ‖g t x‖ ^ 2) :=
    hI.comp_add_right (t • h)
  have hIeq (t : ℝ) : (∫ x, ‖g t x‖ ^ 2) = ∫ x, ‖D x‖ ^ 2 :=
    integral_add_right_eq_self (fun x : Positions n => ‖D x‖ ^ 2) (t • h)
  have hGi : Integrable (fun p : ℝ × Positions n => ‖g p.1 p.2‖ ^ 2)
      (μ.prod volume) := by
    have hG : Continuous (fun p : ℝ × Positions n => ‖g p.1 p.2‖ ^ 2) :=
      (hD.comp (continuous_snd.add (continuous_fst.smul continuous_const))).norm.pow _
    apply (integrable_prod_iff hG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ htranslate, ?_⟩
    have hnorm (t : ℝ) : (∫ x, ‖‖g t x‖ ^ 2‖) = ∫ x, ‖D x‖ ^ 2 := by
      simp only [Real.norm_of_nonneg (sq_nonneg (‖g t _‖))]
      exact hIeq t
    rw [show (fun t : ℝ => ∫ x, ‖‖g t x‖ ^ 2‖) = fun _ => ∫ x, ‖D x‖ ^ 2 from funext hnorm]
    exact integrable_const _
  have hpoint (x : Positions n) : ‖f (x + h) - f x‖ ^ 2 ≤ ∫ t, ‖g t x‖ ^ 2 ∂μ := by
    let F (t : ℝ) := f (x + t • h)
    have hline (t : ℝ) : HasDerivAt (fun u : ℝ => x + u • h) h t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const h).const_add x
    have hd (t : ℝ) : HasDerivAt F (g t x) t :=
      ((hf.differentiable (by simp) (x + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t))
    have hgc : Continuous (fun t => g t x) := hD.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hgi := hgc.intervalIntegrable (μ := volume) (0 : ℝ) 1
    have hgsqi := (hgc.norm.pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      (fun t _ => hd t) hgi
    rw [intervalIntegral.integral_of_le zero_le_one] at heq
    have heq' : (∫ t, g t x ∂μ) = f (x + h) - f x := by simpa [μ, F] using heq
    rw [← heq']
    exact norm_integral_sq_le_integral_norm_sq hgi.1 hgsqi.1
  have hshift : HasCompactSupport (fun x => f (x + h)) :=
    hc.comp_homeomorph (Homeomorph.addRight h)
  have hdiff : HasCompactSupport (fun x => f (x + h) - f x) := hshift.sub hc
  have hdiffc : Continuous (fun x => f (x + h) - f x) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  calc
    _ ≤ ∫ x : Positions n, ∫ t, ‖g t x‖ ^ 2 ∂μ := by
      apply integral_mono ((hdiffc.norm.pow _).integrable_of_hasCompactSupport
        (hdiff.norm.mono fun x => by simp)) hGi.integral_prod_right hpoint
    _ = ∫ t, (∫ x : Positions n, ‖g t x‖ ^ 2) ∂μ := (integral_integral_swap hGi).symm
    _ = ∫ x, ‖D x‖ ^ 2 := by simp [hIeq]

private theorem apply_coordinateDirections_sq_le (T : Positions n →L[ℝ] ℂ)
    (h : Positions n) :
    ‖T h‖ ^ 2 ≤ ((n : ℝ) * ‖h‖ ^ 2) * ∑ i, ∑ j : Fin 3, ‖T (coordinateDirection i j)‖ ^ 2 := by
  let a (ij : Fin n × Fin 3) := ‖h ij.1 ij.2‖
  let b (ij : Fin n × Fin 3) := ‖T (coordinateDirection ij.1 ij.2)‖
  have hexp : (∑ ij : Fin n × Fin 3, h ij.1 ij.2 • coordinateDirection ij.1 ij.2) = h := by
    rw [Fintype.sum_prod_type]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, coordinateDirection]
    rw [Finset.sum_eq_single i]
    · simpa only [Pi.single_eq_same, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (h i)
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  have hnorm : ‖T h‖ ≤ ∑ ij, a ij * b ij := by
    nth_rw 1 [← hexp]
    rw [map_sum]
    simpa only [map_smul, norm_smul, a, b] using
      norm_sum_le Finset.univ (fun ij : Fin n × Fin 3 => h ij.1 ij.2 • T (coordinateDirection ij.1 ij.2))
  have hcoords : (∑ ij, a ij ^ 2) ≤ (n : ℝ) * ‖h‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin n, ‖h i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact (EuclideanSpace.norm_sq_eq (h i)).symm
      _ ≤ ∑ _ : Fin n, ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm h i)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (∑ ij, a ij * b ij) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
    _ ≤ (∑ ij, a ij ^ 2) * (∑ ij, b ij ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      have hb : (∑ ij, b ij ^ 2) = ∑ i, ∑ j, ‖T (coordinateDirection i j)‖ ^ 2 :=
        Fintype.sum_prod_type _
      rw [← hb]
      exact mul_le_mul_of_nonneg_right hcoords (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The scalar translation estimate in terms of the coordinate derivatives
used in the Coulomb kinetic form. -/
theorem integral_norm_sub_add_sq_le (f : Positions n → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : Positions n) :
    (∫ x, ‖f (x + h) - f x‖ ^ 2) ≤
      ((n : ℝ) * ‖h‖ ^ 2) * (∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ f x (coordinateDirection i j)‖ ^ 2) := by
  apply (integral_norm_sub_add_sq_le_directional f hf hc h).trans
  rw [← integral_const_mul]
  have hi (v : Positions n) : Integrable (fun x => ‖fderiv ℝ f x v‖ ^ 2) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow _).integrable_of_hasCompactSupport
      (((hc.fderiv_apply ℝ v).norm).mono fun x => by simp)
  exact integral_mono (hi h) ((integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => hi (coordinateDirection i j)).const_mul _)
    (fun x => apply_coordinateDirections_sq_le (fderiv ℝ f x) h)

end Isomerization
