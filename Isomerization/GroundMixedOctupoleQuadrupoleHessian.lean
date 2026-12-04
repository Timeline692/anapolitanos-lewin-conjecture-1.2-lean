import Isomerization.CoulombOctupoleFrames
import Isomerization.QuadrupoleAngularZeroExit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

/-- Coordinatewise mean of a symmetric cubic, with the indicated weight. -/
def mixedSpatialSymmetricCubic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (C : X → SpatialSymmetricCubic) : SpatialSymmetricCubic :=
  let a (i j k : Fin 3) := ∫ x, f x * (C x).slice i j k ∂μ
  ⟨a 0 0 0, a 1 1 1, a 2 2 2, a 0 0 1, a 0 0 2, a 0 1 1,
    a 1 1 2, a 0 2 2, a 1 2 2, a 0 1 2⟩

theorem slice_mixedSpatialSymmetricCubic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (C : X → SpatialSymmetricCubic) (i j k : Fin 3) :
    (mixedSpatialSymmetricCubic μ f C).slice i j k = ∫ x, f x * (C x).slice i j k ∂μ := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem tracefree_mixedSpatialSymmetricCubic {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (C : X → SpatialSymmetricCubic)
    (hInt : ∀ i j k, Integrable (fun x => f x * (C x).slice i j k) μ)
    (hC : ∀ x, (C x).Tracefree) :
    (mixedSpatialSymmetricCubic μ f C).Tracefree := by
  intro i
  simp only [slice_mixedSpatialSymmetricCubic]
  let a (x : X) := f x * (C x).slice i 0 0
  let b (x : X) := f x * (C x).slice i 1 1
  let c (x : X) := f x * (C x).slice i 2 2
  have ha : Integrable a μ := hInt i 0 0
  have hb : Integrable b μ := hInt i 1 1
  have hc : Integrable c μ := hInt i 2 2
  calc
    _ = (∫ x, (a + b) x ∂μ) + ∫ x, c x ∂μ :=
      congrArg (· + ∫ x, c x ∂μ) (integral_add ha hb).symm
    _ = ∫ x, (a + b + c) x ∂μ := (integral_add (ha.add hb) hc).symm
    _ = 0 := by simp only [Pi.add_apply, a, b, c, ← mul_add, hC _ i, mul_zero, integral_zero]

private theorem spatialHessianMatrix_weighted_sum {ι : Type*} [Fintype ι]
    (F : ι → Spatial → ℝ) (q : ι → ℝ) (e : Spatial) (hF : ∀ i, ContDiffAt ℝ 2 (F i) e) :
    spatialHessianMatrix (fun y => ∑ i, q i * F i y) e =
      ∑ i, q i • spatialHessianMatrix (F i) e := by
  have hNear : (fderiv ℝ (fun y => ∑ i, q i * F i y)) =ᶠ[nhds e]
      (fun y => ∑ i, q i • fderiv ℝ (F i) y) := by
    have hSmooth : ∀ᶠ y in nhds e, ∀ i, ContDiffAt ℝ 2 (F i) y :=
      eventually_all.mpr fun i => (hF i).eventually (by simp)
    filter_upwards [hSmooth] with y hy
    rw [fderiv_fun_sum (fun i _ => ((hy i).differentiableAt (by norm_num)).const_mul (q i))]
    exact Finset.sum_congr rfl fun i _ =>
      (((hy i).differentiableAt (by norm_num)).hasFDerivAt.const_mul (q i)).fderiv
  have hF' (i : ι) : DifferentiableAt ℝ (fderiv ℝ (F i)) e :=
    ((hF i).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  have hDeriv : fderiv ℝ (fun y => ∑ i, q i • fderiv ℝ (F i) y) e =
      ∑ i, q i • fderiv ℝ (fderiv ℝ (F i)) e := by
    rw [fderiv_fun_sum (u := Finset.univ) (A := fun i y => q i • fderiv ℝ (F i) y)
      (fun i _ => (hF' i).const_smul (q i))]
    exact Finset.sum_congr rfl fun i _ => ((hF' i).hasFDerivAt.const_smul (q i)).fderiv
  ext i j
  simp only [spatialHessianMatrix, hNear.fderiv_eq, hDeriv, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply]

private abbrev CubicIndex := Fin 3 × Fin 3 × Fin 3

private def cubicExteriorMonomial (I : CubicIndex) : Spatial → ℝ :=
  exteriorHomogeneousPotential 3 (fun x => x I.1 * x I.2.1 * x I.2.2)

private theorem contDiffAt_exteriorCubic_of_ne {p : Spatial → ℝ} {e : Spatial}
    (hp : ContDiff ℝ 2 p) (he : e ≠ 0) :
    ContDiffAt ℝ 2 (exteriorHomogeneousPotential 3 p) e := by
  have hr : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ ((-7 : ℤ) : ℝ)) e :=
    (contDiffAt_norm ℝ he).rpow_const_of_ne (norm_ne_zero_iff.mpr he)
  have hr' : ContDiffAt ℝ 2 (fun z : Spatial => ‖z‖ ^ (-7 : ℤ)) e := by
    simpa only [Real.rpow_intCast] using hr
  exact hr'.mul hp.contDiffAt

private theorem exteriorHomogeneousPotential_cubic_as_sum (C : SpatialSymmetricCubic) :
    exteriorHomogeneousPotential 3 C.polynomial =
      fun x => ∑ I : CubicIndex, C.slice I.1 I.2.1 I.2.2 * cubicExteriorMonomial I x := by
  funext x
  have h (i : Fin 3) (j k : Fin 3) := C.slice_symm i j k
  unfold exteriorHomogeneousPotential
  simp only [cubicExteriorMonomial, exteriorHomogeneousPotential, SpatialSymmetricCubic.polynomial,
    SpatialSymmetricCubic.slicePolynomial, spatialQuadratic, Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [h 0 1 0, h 0 2 0, h 0 2 1, h 1 1 0, h 1 2 0, h 1 2 1, h 2 1 0, h 2 2 0, h 2 2 1]
  ring

private theorem spatialHessianMatrix_cubic_as_sum (C : SpatialSymmetricCubic) (e : Spatial)
    (he : e ≠ 0) : spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial) e =
      ∑ I : CubicIndex, C.slice I.1 I.2.1 I.2.2 • spatialHessianMatrix (cubicExteriorMonomial I) e := by
  rw [exteriorHomogeneousPotential_cubic_as_sum]
  apply spatialHessianMatrix_weighted_sum
  intro I
  apply contDiffAt_exteriorCubic_of_ne _ he
  let L (i : Fin 3) : Spatial →L[ℝ] ℝ := EuclideanSpace.proj i
  exact ((L I.1).contDiff.mul (L I.2.1).contDiff).mul (L I.2.2).contDiff

/-- The exterior Hessian of a mean cubic is the mean exterior Hessian.
The integral is justified by finitely many weighted Cartesian moments. -/
theorem spatialHessianMatrix_exterior_mixedSpatialSymmetricCubic {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (C : X → SpatialSymmetricCubic)
    (hInt : ∀ i j k, Integrable (fun x => f x * (C x).slice i j k) μ)
    (e : Spatial) (he : e ≠ 0) :
    Integrable (fun x => f x • spatialHessianMatrix
      (exteriorHomogeneousPotential 3 (C x).polynomial) e) μ ∧
    (∫ x, f x • spatialHessianMatrix (exteriorHomogeneousPotential 3 (C x).polynomial) e ∂μ) =
      spatialHessianMatrix (exteriorHomogeneousPotential 3 (mixedSpatialSymmetricCubic μ f C).polynomial) e := by
  let H (I : CubicIndex) := spatialHessianMatrix (cubicExteriorMonomial I) e
  let F (I : CubicIndex) (x : X) := (f x * (C x).slice I.1 I.2.1 I.2.2) • H I
  have hF (I : CubicIndex) : Integrable (F I) μ := (hInt I.1 I.2.1 I.2.2).smul_const _
  have hEq (x : X) : f x • spatialHessianMatrix
      (exteriorHomogeneousPotential 3 (C x).polynomial) e = ∑ I, F I x := by
    rw [spatialHessianMatrix_cubic_as_sum _ _ he, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_smul _ _ _).symm
  refine ⟨(integrable_finset_sum _ (fun I _ => hF I)).congr (Eventually.of_forall fun x => (hEq x).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun I _ => hF I), spatialHessianMatrix_cubic_as_sum _ _ he]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [slice_mixedSpatialSymmetricCubic]
  exact integral_smul_const _ _

/-- A finite list's physical octupole source equals half the Hessian of
its exterior cubic. -/
theorem chargeOctupoleSourceTensor_sum_eq_halfHessian
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) :
    (∑ i, q i • coulombOctupoleSourceTensor e (x i)) =
      (1 / 2 : ℝ) • spatialHessianMatrix
        (exteriorHomogeneousPotential 3 (chargeOctupoleTensor q x).polynomial) e := by
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let F (i : ι) := exteriorHomogeneousPotential 3 (rankOneOctupolePolynomial (x i))
  have hEq : exteriorHomogeneousPotential 3 (chargeOctupoleTensor q x).polynomial =
      fun y => ∑ i, q i * F i y := by
    rw [chargeOctupoleTensor_polynomial]
    funext y
    simp only [F, exteriorHomogeneousPotential, chargeOctupolarPolynomial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hEq, spatialHessianMatrix_weighted_sum F q e (fun i =>
    contDiffAt_exteriorCubic_of_ne (contDiff_rankOneOctupolePolynomial (x i)) he₀),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [coulombOctupoleSourceTensor_eq_halfHessian e (x i) he, smul_comm (q i) (1 / 2 : ℝ)]

/-- The mean physical octupole source equals half the exterior Hessian of
the mean trace-free cubic. -/
theorem integral_chargeOctupoleSourceTensor_eq_halfHessian
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (q : ι → ℝ) (x : X → ι → Spatial) (f : X → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hInt : ∀ i j k, Integrable (fun a => f a * (chargeOctupoleTensor q (x a)).slice i j k) μ) :
    let O (a : X) := ∑ i, q i • coulombOctupoleSourceTensor e (x a i)
    let C := mixedSpatialSymmetricCubic μ f (fun a => chargeOctupoleTensor q (x a))
    Integrable (fun a => f a • O a) μ ∧
    (∫ a, f a • O a ∂μ) = (1 / 2 : ℝ) •
      spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial) e := by
  intro O C
  have he₀ : e ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have h := spatialHessianMatrix_exterior_mixedSpatialSymmetricCubic μ f
    (fun a => chargeOctupoleTensor q (x a)) hInt e he₀
  have hEq (a : X) : f a • O a = (1 / 2 : ℝ) •
      (f a • spatialHessianMatrix (exteriorHomogeneousPotential 3
        (chargeOctupoleTensor q (x a)).polynomial) e) := by
    rw [show O a = _ from chargeOctupoleSourceTensor_sum_eq_halfHessian q (x a) e he, smul_comm]
  refine ⟨(h.1.fun_smul (1 / 2 : ℝ)).congr (Eventually.of_forall fun a => (hEq a).symm), ?_⟩
  simp_rw [hEq, integral_smul]
  exact congrArg ((1 / 2 : ℝ) • ·) h.2

namespace SpatialSO3

/-- A source-frame tensor identity transports strict negative orientations
to the laboratory frames of the same two independently rotated fragments. -/
theorem isPathConnected_of_octupoleQuadrupole_source_coefficient
    (axis₀ : UnitSpatialSphere) (C : SpatialSymmetricCubic) (hCt : C.Tracefree) (hCn : C.Nonzero)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0)
    (P : SpatialSO3 × SpatialSO3 → ℝ)
    (hP : ∀ U V, P (U, V) = Matrix.trace
      (((1 / 2 : ℝ) • spatialHessianMatrix (exteriorHomogeneousPotential 3 C.polynomial)
        (axis axis₀ U⁻¹).val) * rotateQuadrupole (U⁻¹ * V) Q)) :
    IsPathConnected {p | P p < 0} := by
  let F := exteriorHomogeneousPotential 3 C.polynomial
  have hPath := isPathConnected_quadrupoleFrames_exteriorCubic axis₀ Q hQ hQt hQn hCt hCn
  have hPairing (U V : SpatialSO3) : P (U, V) = (1 / 2 : ℝ) *
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) U) Q V := by
    rw [hP, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    change (1 / 2 : ℝ) * traceOrbit (spatialHessianMatrix F (axis axis₀ U⁻¹).val) Q (U⁻¹ * V) =
      (1 / 2 : ℝ) * traceOrbit (U.val * spatialHessianMatrix F (axis axis₀ U⁻¹).val * U.valᵀ) Q V
    rw [traceOrbit_source_conjugate]
  convert hPath using 1
  ext ⟨U,V⟩
  simp only [Set.mem_setOf_eq, hPairing, F]
  constructor <;> intro h <;> linarith only [h]

end SpatialSO3
end Isomerization
