import Isomerization.QuadrupoleAngularZeroExit
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

private theorem integral_bilinear_prod
    {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) {f : X → E} {g : Y → F}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ p : X × Y, L (f p.1) (g p.2) ∂μ.prod ν) = L (∫ x, f x ∂μ) (∫ y, g y ∂ν) := by
  have hInt := hf.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hg
  rw [integral_prod _ hInt]
  have hInner (x : X) : (∫ y, L (f x) (g y) ∂ν) = L (f x) (∫ y, g y ∂ν) :=
    (L (f x)).integral_comp_comm hg
  simp_rw [hInner]
  exact (L.flip (∫ y, g y ∂ν)).integral_comp_comm hf

private theorem bilinear_mul_re_eq
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (A : E) (B : F) (a b : ℂ) :
    L A B * (a * b).re = L (a.re • A) (b.re • B) - L (a.im • A) (b.im • B) := by
  simp only [Complex.mul_re, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem integrable_bilinear_mul_re_prod
    {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (A : X → E) (B : Y → F) (f : X → ℂ) (g : Y → ℂ)
    (hfR : Integrable (fun x => (f x).re • A x) μ)
    (hfI : Integrable (fun x => (f x).im • A x) μ)
    (hgR : Integrable (fun y => (g y).re • B y) ν)
    (hgI : Integrable (fun y => (g y).im • B y) ν) :
    Integrable (fun p : X × Y => L (A p.1) (B p.2) * (f p.1 * g p.2).re) (μ.prod ν) := by
  simp_rw [bilinear_mul_re_eq]
  exact (hfR.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgR).sub
    (hfI.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgI)

theorem integrable_bilinear_mul_complex_prod
    {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (A : X → E) (B : Y → F) (f : X → ℂ) (g : Y → ℂ)
    (hfR : Integrable (fun x => (f x).re • A x) μ)
    (hfI : Integrable (fun x => (f x).im • A x) μ)
    (hgR : Integrable (fun y => (g y).re • B y) ν)
    (hgI : Integrable (fun y => (g y).im • B y) ν) :
    Integrable (fun p : X × Y => (L (A p.1) (B p.2) : ℂ) * (f p.1 * g p.2)) (μ.prod ν) := by
  apply Integrable.re_im_iff.mp
  constructor
  · change Integrable (fun p : X × Y => ((L (A p.1) (B p.2) : ℂ) * (f p.1 * g p.2)).re) _
    have hRe (p : X × Y) : ((L (A p.1) (B p.2) : ℂ) * (f p.1 * g p.2)).re =
        L (A p.1) (B p.2) * (f p.1 * g p.2).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [hRe] using integrable_bilinear_mul_re_prod L A B f g hfR hfI hgR hgI
  · change Integrable (fun p : X × Y => ((L (A p.1) (B p.2) : ℂ) * (f p.1 * g p.2)).im) _
    have hIm (p : X × Y) : ((L (A p.1) (B p.2) : ℂ) * (f p.1 * g p.2)).im =
        L ((f p.1).re • A p.1) ((g p.2).im • B p.2) +
          L ((f p.1).im • A p.1) ((g p.2).re • B p.2) := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, map_smul,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    simp_rw [hIm]
    exact (hfR.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgI).add
      (hfI.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgR)

/-- For complex product densities, the real part of a weighted real
bilinear form separates into the real-real and imaginary-imaginary moments. -/
theorem integral_bilinear_mul_re_prod
    {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (A : X → E) (B : Y → F) (f : X → ℂ) (g : Y → ℂ)
    (hfR : Integrable (fun x => (f x).re • A x) μ)
    (hfI : Integrable (fun x => (f x).im • A x) μ)
    (hgR : Integrable (fun y => (g y).re • B y) ν)
    (hgI : Integrable (fun y => (g y).im • B y) ν) :
    (∫ p : X × Y, L (A p.1) (B p.2) * (f p.1 * g p.2).re ∂μ.prod ν) =
      L (∫ x, (f x).re • A x ∂μ) (∫ y, (g y).re • B y ∂ν) -
        L (∫ x, (f x).im • A x ∂μ) (∫ y, (g y).im • B y ∂ν) := by
  simp_rw [bilinear_mul_re_eq]
  rw [integral_sub (hfR.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgR)
    (hfI.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hgI),
    integral_bilinear_prod L hfR hgR, integral_bilinear_prod L hfI hgI]

namespace SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private theorem integral_symm_tracefree {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → M} (hf : Integrable f μ) (hS : ∀ x, (f x)ᵀ = f x)
    (hT : ∀ x, (f x).trace = 0) :
    (∫ x, f x ∂μ)ᵀ = (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ).trace = 0 := by
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let tr : M →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have hT' (x : X) : T (f x) = f x := hS x
  have htr' (x : X) : tr (f x) = 0 := hT x
  change T (∫ x, f x ∂μ) = (∫ x, f x ∂μ) ∧ tr (∫ x, f x ∂μ) = 0
  rw [← T.integral_comp_comm hf, ← tr.integral_comp_comm hf]
  simp [hT', htr']

/-- Real and imaginary moment arrays of the complex product weights. -/
def jointQuadrupoleMoment {X κ : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : X → M) (f : κ → X → ℂ) (imaginarySign : ℝ) : κ ⊕ κ → M :=
  Sum.elim (fun i => ∫ x, (f i x).re • A x ∂μ)
    (fun i => ∫ x, (imaginarySign * (f i x).im) • A x ∂μ)

/-- The joint angular coefficient uses the integrated real and imaginary
moment arrays, with the minus sign on the second imaginary array. -/
theorem jointQuadrupoleAngular_of_product_integrals
    {X Y κ : Type*} [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (L : M →L[ℝ] M →L[ℝ] ℝ) (A : X → M) (B : Y → M)
    (f : κ → X → ℂ) (g : κ → Y → ℂ)
    (hAS : ∀ x, (A x)ᵀ = A x) (hAT : ∀ x, (A x).trace = 0)
    (hBS : ∀ y, (B y)ᵀ = B y) (hBT : ∀ y, (B y).trace = 0)
    (hfR : ∀ i, Integrable (fun x => (f i x).re • A x) μ)
    (hfI : ∀ i, Integrable (fun x => (f i x).im • A x) μ)
    (hgR : ∀ i, Integrable (fun y => (g i y).re • B y) ν)
    (hgI : ∀ i, Integrable (fun y => (g i y).im • B y) ν) :
    let Q := jointQuadrupoleMoment μ A f 1
    let R := jointQuadrupoleMoment ν B g (-1)
    (
      (∀ l, (Q l)ᵀ = Q l) ∧ (∀ l, (Q l).trace = 0) ∧
      (∀ l, (R l)ᵀ = R l) ∧ (∀ l, (R l).trace = 0) ∧
      ∀ p : SpatialSO3 × SpatialSO3,
        (∑ i, ∫ w : X × Y, L (rotateQuadrupole p.1 (A w.1)) (rotateQuadrupole p.2 (B w.2)) *
          (f i w.1 * g i w.2).re ∂μ.prod ν) = jointQuadrupoleAngular L Q R p) := by
  let Q : κ ⊕ κ → M := Sum.elim
    (fun i => ∫ x, (f i x).re • A x ∂μ) (fun i => ∫ x, (f i x).im • A x ∂μ)
  let R : κ ⊕ κ → M := Sum.elim
    (fun i => ∫ y, (g i y).re • B y ∂ν) (fun i => ∫ y, (-(g i y).im) • B y ∂ν)
  have hQA (l : κ ⊕ κ) : (Q l)ᵀ = Q l ∧ (Q l).trace = 0 := by
    cases l with
    | inl i =>
      exact integral_symm_tracefree (hfR i) (fun _ => by simp only [Matrix.transpose_smul, hAS])
        (fun _ => by simp only [Matrix.trace_smul, hAT, smul_zero])
    | inr i =>
      exact integral_symm_tracefree (hfI i) (fun _ => by simp only [Matrix.transpose_smul, hAS])
        (fun _ => by simp only [Matrix.trace_smul, hAT, smul_zero])
  have hRB (l : κ ⊕ κ) : (R l)ᵀ = R l ∧ (R l).trace = 0 := by
    cases l with
    | inl i =>
      exact integral_symm_tracefree (hgR i) (fun _ => by simp only [Matrix.transpose_smul, hBS])
        (fun _ => by simp only [Matrix.trace_smul, hBT, smul_zero])
    | inr i =>
      apply integral_symm_tracefree
      · simpa only [neg_smul] using (hgI i).neg
      · intro y
        simp only [Matrix.transpose_smul, hBS]
      · intro y
        simp only [Matrix.trace_smul, hBT, smul_zero]
  have hQ : jointQuadrupoleMoment μ A f 1 = Q := by
    funext l
    cases l <;> simp only [jointQuadrupoleMoment, Q, Sum.elim_inl, Sum.elim_inr, one_mul]
  have hR : jointQuadrupoleMoment ν B g (-1) = R := by
    funext l
    cases l <;> simp only [jointQuadrupoleMoment, R, Sum.elim_inl, Sum.elim_inr, neg_one_mul]
  dsimp only
  rw [hQ, hR]
  refine ⟨fun l => (hQA l).1, fun l => (hQA l).2,
    fun l => (hRB l).1, fun l => (hRB l).2, fun p => ?_⟩
  let U := (rotateQuadrupole p.1).toContinuousLinearMap
  let V := (rotateQuadrupole p.2).toContinuousLinearMap
  let F := (L.flip.comp V).flip.comp U
  have hF (C D : M) : F C D = L (rotateQuadrupole p.1 C) (rotateQuadrupole p.2 D) := rfl
  rw [jointQuadrupoleAngular, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Q, R, Sum.elim_inl, Sum.elim_inr, neg_smul, integral_neg, map_neg, ← hF]
  simpa only [sub_eq_add_neg] using integral_bilinear_mul_re_prod F A B (f i) (g i)
    (hfR i) (hfI i) (hgR i) (hgI i)

/-- Existence form of the integrated real and imaginary moment representation. -/
theorem exists_jointQuadrupoleAngular_of_product_integrals
    {X Y κ : Type*} [Fintype κ] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (L : M →L[ℝ] M →L[ℝ] ℝ) (A : X → M) (B : Y → M)
    (f : κ → X → ℂ) (g : κ → Y → ℂ)
    (hAS : ∀ x, (A x)ᵀ = A x) (hAT : ∀ x, (A x).trace = 0)
    (hBS : ∀ y, (B y)ᵀ = B y) (hBT : ∀ y, (B y).trace = 0)
    (hfR : ∀ i, Integrable (fun x => (f i x).re • A x) μ)
    (hfI : ∀ i, Integrable (fun x => (f i x).im • A x) μ)
    (hgR : ∀ i, Integrable (fun y => (g i y).re • B y) ν)
    (hgI : ∀ i, Integrable (fun y => (g i y).im • B y) ν) :
    ∃ Q R : κ ⊕ κ → M,
      (∀ l, (Q l)ᵀ = Q l) ∧ (∀ l, (Q l).trace = 0) ∧
      (∀ l, (R l)ᵀ = R l) ∧ (∀ l, (R l).trace = 0) ∧
      ∀ p : SpatialSO3 × SpatialSO3,
        (∑ i, ∫ w : X × Y, L (rotateQuadrupole p.1 (A w.1)) (rotateQuadrupole p.2 (B w.2)) *
          (f i w.1 * g i w.2).re ∂μ.prod ν) = jointQuadrupoleAngular L Q R p :=
  ⟨_, _, jointQuadrupoleAngular_of_product_integrals L A B f g hAS hAT hBS hBT hfR hfI hgR hgI⟩

end SpatialSO3
end Isomerization
