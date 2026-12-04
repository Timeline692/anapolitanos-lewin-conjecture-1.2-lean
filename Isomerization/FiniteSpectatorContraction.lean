import Isomerization.ProductL2Coefficients
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem ae_l2ProductTensor_finset_sum {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (a : I → Lp ℂ 2 μ) (b : I → Lp ℂ 2 ν) (s : Finset I) :
    (fun p : X × Y => (∑ i ∈ s, l2ProductTensor (a i) (b i)) p) =ᵐ[μ.prod ν]
      fun p => ∑ i ∈ s, a i p.1 * b i p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℂ (2 : ENNReal) (μ.prod ν))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (l2ProductTensor (a i) (b i)) (∑ j ∈ s, l2ProductTensor (a j) (b j)),
      l2ProductTensor_ae (a i) (b i), ih] with p hsum hi' hs
    rw [hsum, Pi.add_apply, hi', hs]

set_option maxHeartbeats 6500000 in
/-- A bounded observable depending only on the active coordinates has
an exact diagonal sum over a finite orthonormal spectator family. -/
theorem integral_spectatorTensorSum_diag {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [Fintype I]
    (f : X → ℝ) (hf : Measurable f) {B : ℝ} (hBound : ∀ x, |f x| ≤ B)
    (a : I → Lp ℂ 2 μ) (b : I → Lp ℂ 2 ν) (hb : Orthonormal ℂ b) :
    let w := ∑ i, l2ProductTensor (a i) (b i)
    ∫ p : X × Y, f p.1 * ‖w p‖ ^ 2 ∂μ.prod ν =
      ∑ i, ∫ x, f x * ‖a i x‖ ^ 2 ∂μ := by
  intro w
  classical
  let A (i j : I) (x : X) := (f x : ℂ) * inner ℂ (a i x) (a j x)
  let C (i j : I) (y : Y) := inner ℂ (b i y) (b j y)
  let G (i j : I) (p : X × Y) := A i j p.1 * C i j p.2
  have hA (i j : I) : Integrable (A i j) μ := by
    have h := L2.integrable_inner (𝕜 := ℂ) (a i) (a j)
    apply (h.norm.const_mul B).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable).mul h.aestronglyMeasurable
    · refine .of_forall fun x => ?_
      dsimp only [A]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
  have hC (i j : I) : Integrable (C i j) ν := L2.integrable_inner (𝕜 := ℂ) (b i) (b j)
  have hG (i j : I) : Integrable (G i j) (μ.prod ν) := (hA i j).mul_prod (hC i j)
  have hEq : (∫ p : X × Y, ((f p.1 * ‖w p‖ ^ 2 : ℝ) : ℂ) ∂μ.prod ν) =
      ∫ p, ∑ i, ∑ j, G i j p ∂μ.prod ν := by
    apply integral_congr_ae
    filter_upwards [ae_l2ProductTensor_finset_sum a b Finset.univ] with p hp
    change (w p : ℂ) = (∑ i, a i p.1 * b i p.2) at hp
    have hSq : inner ℂ (w p) (w p) = Complex.ofReal (‖w p‖ ^ 2) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).trans (Complex.ofReal_pow _ _).symm
    rw [Complex.ofReal_mul, ← hSq, hp,
      sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [G, A, C, RCLike.inner_apply', map_mul]
    ring
  have hTerm (i j : I) : (∫ p, G i j p ∂μ.prod ν) =
      (∫ x, A i j x ∂μ) * (if i = j then 1 else 0) := by
    rw [integral_prod_mul]
    change (∫ x, A i j x ∂μ) * (∫ y, inner ℂ (b i y) (b j y) ∂ν) = _
    rw [← MeasureTheory.L2.inner_def, (orthonormal_iff_ite.mp hb) i j]
  have hDiag (i : I) : (∫ x, A i i x ∂μ) = Complex.ofReal (∫ x, f x * ‖a i x‖ ^ 2 ∂μ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    simp only [A, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow, Complex.ofReal_mul]; rfl
  have hIntSum : (∫ p, ∑ i, ∑ j, G i j p ∂μ.prod ν) =
      ∑ i, ∑ j, ∫ p, G i j p ∂μ.prod ν := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hG i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => hG i j
  rw [hIntSum] at hEq
  simp only [hTerm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hDiag,
    ← Complex.ofReal_sum, integral_complex_ofReal] at hEq
  exact Complex.ofReal_injective hEq

private def swapMiddleProduct {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] : (X × Y) × Z ≃ᵐ (X × Z) × Y :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

private theorem measurePreserving_swapMiddleProduct {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (τ : Measure Z) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (swapMiddleProduct (X := X) (Y := Y) (Z := Z)) ((μ.prod ν).prod τ) ((μ.prod τ).prod ν) :=
  (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ τ ν)).comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := τ))).comp
      (measurePreserving_prodAssoc μ ν τ))

set_option maxHeartbeats 4800000 in
/-- Regroup the original pair and the independent third factor, retaining
the first and third coordinates as the new active pair. The bounded
active-pair observable then contracts over the orthonormal old partner. -/
theorem integral_threeFactorSpectatorContraction {X Y Z I : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {τ : Measure Z} [SFinite μ] [SFinite ν] [SFinite τ] [Fintype I]
    (f : X × Z → ℝ) (hf : Measurable f) {B : ℝ} (hBound : ∀ x, |f x| ≤ B)
    (a : I → Lp ℂ 2 μ) (b : I → Lp ℂ 2 ν) (c : Lp ℂ 2 τ) (hb : Orthonormal ℂ b) :
    let w := l2ProductTensor (∑ i, l2ProductTensor (a i) (b i)) c
    ∫ p : (X × Y) × Z, f (p.1.1, p.2) * ‖w p‖ ^ 2 ∂(μ.prod ν).prod τ =
      ∑ i, ∫ q : X × Z, f q * ‖l2ProductTensor (a i) c q‖ ^ 2 ∂μ.prod τ := by
  intro w
  let E : (X × Y) × Z ≃ᵐ (X × Z) × Y := swapMiddleProduct
  have hE := MeasurePreserving.symm E (measurePreserving_swapMiddleProduct μ ν τ)
  let W := ∑ i, l2ProductTensor (l2ProductTensor (a i) c) (b i)
  have hW : (fun p : (X × Z) × Y => w (E.symm p)) =ᵐ[(μ.prod τ).prod ν] fun p => W p := by
    have hOld := hE.quasiMeasurePreserving.ae (l2ProductTensor_ae
      (∑ i, l2ProductTensor (a i) (b i)) c)
    have hOldSum := ((Measure.quasiMeasurePreserving_fst (μ := μ.prod ν) (ν := τ)).comp
      hE.quasiMeasurePreserving).ae (ae_l2ProductTensor_finset_sum a b Finset.univ)
    have hNewSum := ae_l2ProductTensor_finset_sum (fun i => l2ProductTensor (a i) c) b Finset.univ
    have hNew : ∀ᵐ p : (X × Z) × Y ∂(μ.prod τ).prod ν,
        ∀ i, l2ProductTensor (a i) c p.1 = a i p.1.1 * c p.1.2 := by
      rw [eventually_all]
      exact fun i => (Measure.quasiMeasurePreserving_fst (μ := μ.prod τ) (ν := ν)).ae
        (l2ProductTensor_ae (a i) c)
    filter_upwards [hOld, hOldSum, hNewSum, hNew] with p hp hsum hWSum hFactor
    change w (E.symm p) = (∑ i, l2ProductTensor (a i) (b i)) (E.symm p).1 * c (E.symm p).2 at hp
    change (∑ i, l2ProductTensor (a i) (b i)) (E.symm p).1 =
      ∑ i, a i (E.symm p).1.1 * b i (E.symm p).1.2 at hsum
    change W p = ∑ i, l2ProductTensor (a i) c p.1 * b i p.2 at hWSum
    rw [hp, hsum, hWSum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hFactor i]; exact mul_right_comm _ _ _
  calc
    _ = ∫ p : (X × Z) × Y, f p.1 * ‖w (E.symm p)‖ ^ 2 ∂(μ.prod τ).prod ν :=
      (hE.integral_comp' (fun p : (X × Y) × Z => f (p.1.1, p.2) * ‖w p‖ ^ 2)).symm
    _ = ∫ p : (X × Z) × Y, f p.1 * ‖W p‖ ^ 2 ∂(μ.prod τ).prod ν := by
      apply integral_congr_ae
      filter_upwards [hW] with p hp
      rw [hp]
    _ = _ := integral_spectatorTensorSum_diag f hf hBound (fun i => l2ProductTensor (a i) c) b hb

end Isomerization
