import Isomerization.Descent
import Isomerization.SmoothPositivePart
import Isomerization.SpatialHessianMatrix

open Set Filter
open scoped Topology Matrix

noncomputable section
namespace Isomerization

/-- A smooth increasing convex scalar function preserves the sign of the
Hessian trace of a twice differentiable spatial function. -/
theorem trace_spatialHessianMatrix_comp_nonneg
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {f : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (hTrace : 0 ≤ (spatialHessianMatrix f x).trace)
    (hFirst : 0 ≤ deriv φ (f x)) (hSecond : 0 ≤ deriv (deriv φ) (f x)) :
    0 ≤ (spatialHessianMatrix (φ ∘ f) x).trace := by
  let a := deriv φ ∘ f
  let B := fderiv ℝ f
  have hφD := hφ.differentiable (by norm_num)
  have hφDD : Differentiable ℝ (deriv φ) :=
    ((show ContDiff ℝ (1 + 1) φ from hφ).deriv').differentiable le_rfl
  have hNearby : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hEq : fderiv ℝ (φ ∘ f) =ᶠ[𝓝 x] a • B := by
    filter_upwards [hNearby] with y hy
    exact ((hφD (f y)).hasDerivAt.comp_hasFDerivAt y hy.hasFDerivAt).fderiv
  have hfD := hf.differentiableAt (by norm_num)
  have hBD : DifferentiableAt ℝ B x := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ha := (hφDD (f x)).hasDerivAt.comp_hasFDerivAt x hfD.hasFDerivAt
  have haEq : fderiv ℝ a x = deriv (deriv φ) (f x) • B x := ha.fderiv
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hDiag (i : Fin 3) :
      spatialHessianMatrix (φ ∘ f) x i i =
        deriv φ (f x) * spatialHessianMatrix f x i i +
        deriv (deriv φ) (f x) * (B x (b i)) ^ 2 := by
    change fderiv ℝ (fderiv ℝ (φ ∘ f)) x (b i) (b i) = _
    rw [hEq.fderiv_eq, fderiv_smul ha.differentiableAt hBD, haEq]
    simp only [spatialHessianMatrix, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp_apply, B, b]
    ring
  have hIdentity : (spatialHessianMatrix (φ ∘ f) x).trace =
      deriv φ (f x) * (spatialHessianMatrix f x).trace +
      deriv (deriv φ) (f x) * ∑ i, (B x (b i)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, hDiag, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hIdentity]
  exact add_nonneg (mul_nonneg hFirst hTrace) (mul_nonneg hSecond (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Restrict a scalar cutoff to the inverse image of the chosen physical
component in the open exterior domain. -/
def capComponentCutoff {X Y : Type*} [TopologicalSpace X] (O : Set Y)
    (realize : Y → X) (U : Set X) (a : X) (φ : ℝ → ℝ) (g : Y → ℝ) : Y → ℝ :=
  (O ∩ realize ⁻¹' pathComponentIn U a).indicator (φ ∘ g)

/-- The positive support records both the chosen physical component and
strict positivity of the original scalar function. -/
theorem capComponentPositivePart_pos_iff {X Y : Type*} [TopologicalSpace X]
    (O : Set Y) (realize : Y → X) (U : Set X) (a : X) (g : Y → ℝ) (x : Y) :
    0 < capComponentCutoff O realize U a (fun t => max t 0) g x ↔
      x ∈ O ∩ realize ⁻¹' pathComponentIn U a ∧ 0 < g x := by
  by_cases h : x ∈ O ∩ realize ⁻¹' pathComponentIn U a
  · simp [capComponentCutoff, h]
  · simp [capComponentCutoff, h]

/-- At each exterior point the cutoff agrees locally with its original
scalar expression or with zero. The strict buffer supplies the zero
neighborhood at a point outside the physical strict sublevel. -/
theorem capComponentCutoff_eventually_eq_or_zero
    {X Y : Type*} [TopologicalSpace X] [LocPathConnectedSpace X] [TopologicalSpace Y]
    {O : Set Y} (hO : IsOpen O) {realize : Y → X} (hRealize : ContinuousOn realize O)
    {U : Set X} (hU : IsOpen U) (a : X) {φ : ℝ → ℝ} (hφ : ∀ t ≤ 0, φ t = 0)
    {g : Y → ℝ} (hG : ContinuousOn g O)
    (hOutside : ∀ y ∈ O, realize y ∉ U → g y < 0) {x : Y} (hx : x ∈ O) :
    capComponentCutoff O realize U a φ g =ᶠ[𝓝 x] φ ∘ g ∨
      capComponentCutoff O realize U a φ g =ᶠ[𝓝 x] 0 := by
  let C := pathComponentIn U a
  let S := O ∩ realize ⁻¹' C
  have hO' := hO.mem_nhds hx
  have hR := (hRealize x hx).continuousAt hO'
  by_cases hC : realize x ∈ C
  · left
    filter_upwards [hO', hR.eventually ((hU.pathComponentIn a).mem_nhds hC)] with y hyO hyC
    exact indicator_of_mem (show y ∈ S from ⟨hyO, hyC⟩) _
  right
  by_cases hxU : realize x ∈ U
  · have hNot : realize x ∈ (closure C)ᶜ :=
      fun hc => hC (mem_pathComponentIn_of_mem_closure_of_isOpen hU hxU hc)
    filter_upwards [hR.eventually (isClosed_closure.isOpen_compl.mem_nhds hNot)] with y hy
    exact indicator_of_notMem (show y ∉ S from fun hs => hy (subset_closure hs.2)) _
  · have hNegative : g x < 0 := hOutside x hx hxU
    have hG' := (hG x hx).continuousAt hO'
    filter_upwards [hG'.eventually (Iio_mem_nhds hNegative)] with y hy
    by_cases hs : y ∈ S
    · exact (indicator_of_mem hs _).trans (hφ (g y) (show g y < 0 from hy).le)
    · exact indicator_of_notMem hs _

/-- The positive part restricted to the physical component is continuous
through its boundary in the exterior domain. -/
theorem continuousOn_capComponentPositivePart
    {X Y : Type*} [TopologicalSpace X] [LocPathConnectedSpace X] [TopologicalSpace Y]
    {O : Set Y} (hO : IsOpen O) {realize : Y → X} (hRealize : ContinuousOn realize O)
    {U : Set X} (hU : IsOpen U) (a : X) {g : Y → ℝ} (hG : ContinuousOn g O)
    (hOutside : ∀ y ∈ O, realize y ∉ U → g y < 0) :
    ContinuousOn (capComponentCutoff O realize U a (fun t => max t 0) g) O := by
  intro x hx
  have hPosPart : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hc := hPosPart.continuousAt.comp ((hG x hx).continuousAt (hO.mem_nhds hx))
  rcases capComponentCutoff_eventually_eq_or_zero hO hRealize hU a
    (fun _ ht => max_eq_right ht) hG hOutside hx with hEq | hEq
  · exact (hc.congr_of_eventuallyEq hEq).continuousWithinAt
  · exact (continuousAt_const.congr_of_eventuallyEq hEq).continuousWithinAt

private theorem spatialHessianMatrix_congr_of_eventuallyEq {f g : Spatial → ℝ} {x : Spatial}
    (h : f =ᶠ[𝓝 x] g) : spatialHessianMatrix f x = spatialHessianMatrix g x := by
  have hD : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.fderiv
  have hDD : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := hD.fderiv_eq
  ext i j
  exact congrArg (fun L : Spatial →L[ℝ] (Spatial →L[ℝ] ℝ) =>
    L (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) hDD

/-- The smoothed positive-part cutoffs have nonnegative Hessian trace
throughout the exterior, including where they are extended by zero. -/
theorem smoothPositiveComponentCutoff_contDiffOn_and_trace_nonneg
    {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {O : Set Spatial} (hO : IsOpen O) {realize : Spatial → X} (hRealize : ContinuousOn realize O)
    {U : Set X} (hU : IsOpen U) (a : X) {g : Spatial → ℝ} (hG : ContDiffOn ℝ 2 g O)
    (hOutside : ∀ y ∈ O, realize y ∉ U → g y < 0)
    (hTrace : ∀ y ∈ O, 0 ≤ (spatialHessianMatrix g y).trace) {ε : ℝ} (hε : 0 < ε) :
    let w := capComponentCutoff O realize U a (smoothPositivePart ε) g
    ContDiffOn ℝ 2 w O ∧ ∀ x ∈ O, 0 ≤ (spatialHessianMatrix w x).trace := by
  let w := capComponentCutoff O realize U a (smoothPositivePart ε) g
  have hPoint (x) (hx : x ∈ O) : ContDiffAt ℝ 2 w x ∧ 0 ≤ (spatialHessianMatrix w x).trace := by
    have hxG := hG.contDiffAt (hO.mem_nhds hx)
    rcases capComponentCutoff_eventually_eq_or_zero hO hRealize hU a
      (fun _ ht => smoothPositivePart_eq_zero_of_nonpos hε ht) hG.continuousOn hOutside hx with hEq | hEq
    · have hSmooth := contDiff_smoothPositivePart ε
      refine ⟨(hSmooth.contDiffAt.comp x hxG).congr_of_eventuallyEq hEq, ?_⟩
      change 0 ≤ (spatialHessianMatrix w x).trace
      rw [spatialHessianMatrix_congr_of_eventuallyEq hEq]
      exact trace_spatialHessianMatrix_comp_nonneg hSmooth hxG (hTrace x hx)
        (deriv_smoothPositivePart_nonneg ε _) (deriv_deriv_smoothPositivePart_nonneg hε _)
    · refine ⟨(contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hEq, ?_⟩
      change 0 ≤ (spatialHessianMatrix w x).trace
      rw [spatialHessianMatrix_congr_of_eventuallyEq hEq]
      simp [spatialHessianMatrix, Matrix.trace]
  exact ⟨fun x hx => (hPoint x hx).1.contDiffWithinAt, fun x hx => (hPoint x hx).2⟩

end Isomerization
