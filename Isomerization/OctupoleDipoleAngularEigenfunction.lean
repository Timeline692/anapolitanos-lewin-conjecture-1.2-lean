import Isomerization.DipoleAngularFlowEigenfunctions
import Isomerization.ProductOctupoleDipoleConnectivity
import Isomerization.ExteriorCoulombMultipoleHarmonic

open InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace Matrix

noncomputable section
namespace Isomerization

private theorem trace_spatialHessianMatrix_sum_angular {ι : Type*} (s : Finset ι)
    (F : ι → Spatial → ℝ) (hF : ∀ i, ContDiff ℝ 2 (F i)) (x : Spatial) :
    (spatialHessianMatrix (fun y => ∑ i ∈ s, F i y) x).trace =
      ∑ i ∈ s, (spatialHessianMatrix (F i) x).trace := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h : spatialHessianMatrix (0 : Spatial → ℝ) x = 0 :=
      (spatialHessianMatrix_eq_zero_iff _ _).mpr (by simp)
    change (spatialHessianMatrix (0 : Spatial → ℝ) x).trace = 0
    rw [h, Matrix.trace_zero]
  | insert i s hi ih =>
    have hS : ContDiff ℝ 2 (fun y => ∑ j ∈ s, F j y) := ContDiff.sum fun j _ => hF j
    simp only [Finset.sum_insert hi]
    rw [trace_spatialHessianMatrix_add (hF i).contDiffAt hS.contDiffAt, ih]

private theorem rankOneOctupolePolynomial_swap (a x : Spatial) :
    rankOneOctupolePolynomial a x = rankOneOctupolePolynomial x a := by
  rw [rankOneOctupolePolynomial, rankOneOctupolePolynomial, real_inner_comm a x]
  ring

private theorem rankOneOctupolePolynomial_eq_negDirection (a x : Spatial) :
    rankOneOctupolePolynomial a x = -coulombDirectionReal a 3 x := by
  change (1 / 2 : ℝ) * (5 * ⟪a, x⟫_ℝ ^ 3 - 3 * ‖a‖ ^ 2 * (‖x‖ ^ 2 * ⟪a, x⟫_ℝ)) =
    -((-5 / 2 : ℝ) * ⟪a, x⟫_ℝ ^ 3 + (3 / 2) * (⟪a, x⟫_ℝ * (‖a‖ ^ 2 * ‖x‖ ^ 2)))
  ring

private theorem trace_rankOneOctupolePolynomial (a x : Spatial) :
    (spatialHessianMatrix (rankOneOctupolePolynomial a) x).trace = 0 := by
  have hEq : rankOneOctupolePolynomial a = fun y => (-1 : ℝ) * coulombDirectionReal a 3 y :=
    funext fun y => by rw [rankOneOctupolePolynomial_eq_negDirection, neg_one_mul]
  rw [hEq, trace_spatialHessianMatrix_const_mul (contDiff_coulombDirectionReal a 3).contDiffAt,
    trace_spatialHessianMatrix_coulombDirectionReal, mul_zero]

/-- The physical cubic–linear Coulomb factor for a zonal octupole
and a target dipole at the given unit separation. -/
def zonalOctupoleDipoleKernel (e : Spatial) (p : Spatial × Spatial) : ℝ :=
  ⟪coulombQuarticDipoleFactor e p.1, p.2⟫_ℝ

private theorem zonalOctupoleDipoleKernel_formula (e a b : Spatial) :
    zonalOctupoleDipoleKernel e (a, b) =
      ((-140 * ⟪e, a⟫_ℝ ^ 3 + 60 * ⟪e, a⟫_ℝ * ‖a‖ ^ 2) / 8) * ⟪e, b⟫_ℝ +
        ((60 * ⟪e, a⟫_ℝ ^ 2 - 12 * ‖a‖ ^ 2) / 8) * ⟪a, b⟫_ℝ := by
  simp only [zonalOctupoleDipoleKernel, coulombQuarticDipoleFactor, inner_add_left, real_inner_smul_left]

private theorem zonalOctupoleDipoleKernel_centered (e a b : Spatial) (he : ‖e‖ = 1) :
    zonalOctupoleDipoleKernel e (a, b) =
      (2 / 3 : ℝ) * rankOneOctupolePolynomial a (e + b) +
        (-2 / 3 : ℝ) * rankOneOctupolePolynomial a (e - b) +
        (-1 / 12 : ℝ) * rankOneOctupolePolynomial a (e + (2 : ℝ) • b) +
        (1 / 12 : ℝ) * rankOneOctupolePolynomial a (e - (2 : ℝ) • b) +
        (-7 * ⟪e, b⟫_ℝ) * rankOneOctupolePolynomial a e := by
  rw [zonalOctupoleDipoleKernel_formula]
  simp only [rankOneOctupolePolynomial, inner_add_right, inner_sub_right, real_inner_smul_right,
    norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    he, one_pow]
  rw [real_inner_comm e a]
  ring

theorem trace_zonalOctupoleDipoleKernel_source (e b x : Spatial) (he : ‖e‖ = 1) :
    (spatialHessianMatrix (fun a => zonalOctupoleDipoleKernel e (a, b)) x).trace = 0 := by
  let z : Fin 5 → Spatial := ![e + b, e - b, e + (2 : ℝ) • b, e - (2 : ℝ) • b, e]
  let c : Fin 5 → ℝ := ![2 / 3, -2 / 3, -1 / 12, 1 / 12, -7 * ⟪e, b⟫_ℝ]
  let F (i : Fin 5) (a : Spatial) := c i * rankOneOctupolePolynomial (z i) a
  have hEq : (fun a => zonalOctupoleDipoleKernel e (a, b)) = fun a => ∑ i, F i a := by
    funext a
    rw [zonalOctupoleDipoleKernel_centered e a b he]
    simp only [F, z, c, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [rankOneOctupolePolynomial_swap a]
    ring
  rw [hEq, trace_spatialHessianMatrix_sum_angular Finset.univ F
    (fun i => contDiff_const.mul (contDiff_rankOneOctupolePolynomial (z i)))]
  apply Finset.sum_eq_zero
  intro i _
  change (spatialHessianMatrix (fun a => c i * rankOneOctupolePolynomial (z i) a) x).trace = 0
  rw [trace_spatialHessianMatrix_const_mul (contDiff_rankOneOctupolePolynomial (z i)).contDiffAt,
    trace_rankOneOctupolePolynomial, mul_zero]

theorem trace_zonalOctupoleDipoleKernel_target (e a y : Spatial) :
    (spatialHessianMatrix (fun b => zonalOctupoleDipoleKernel e (a, b)) y).trace = 0 := by
  let L := innerSL ℝ (coulombQuarticDipoleFactor e a)
  have hD : fderiv ℝ (fun b => L b) = fun _ => L := funext fun _ => L.fderiv
  change (spatialHessianMatrix (fun b => L b) y).trace = 0
  simp [spatialHessianMatrix, hD, Matrix.trace, Matrix.diag]

private theorem contDiff_zonalOctupoleDipoleKernel (e : Spatial) :
    ContDiff ℝ 2 (zonalOctupoleDipoleKernel e) := by
  have hs : ContDiff ℝ 2 (fun p : Spatial × Spatial => ⟪e, p.1⟫_ℝ) :=
    (innerSL ℝ e).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ 2 (fun p : Spatial × Spatial => ‖p.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_fst
  have hu : ContDiff ℝ 2 (fun p : Spatial × Spatial => ⟪p.1, p.2⟫_ℝ) :=
    ContDiff.inner ℝ contDiff_fst contDiff_snd
  have hv : ContDiff ℝ 2 (fun p : Spatial × Spatial => ⟪e, p.2⟫_ℝ) :=
    (innerSL ℝ e).contDiff.comp contDiff_snd
  unfold zonalOctupoleDipoleKernel
  simp only [coulombQuarticDipoleFactor, inner_add_left, real_inner_smul_left]
  fun_prop

private theorem zonalOctupoleDipoleKernel_source_smul (e a b : Spatial) (t : ℝ) (ht : 0 < t) :
    zonalOctupoleDipoleKernel e (t • a, b) = t ^ (3 : ℕ) * zonalOctupoleDipoleKernel e (a, b) := by
  simp only [zonalOctupoleDipoleKernel_formula, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ht.le]
  ring

private theorem zonalOctupoleDipoleKernel_target_smul (e a b : Spatial) (t : ℝ) :
    zonalOctupoleDipoleKernel e (a, t • b) = t ^ (1 : ℕ) * zonalOctupoleDipoleKernel e (a, b) := by
  simp only [zonalOctupoleDipoleKernel, real_inner_smul_right, pow_one]

set_option maxHeartbeats 1200000 in
private theorem trace_inner_cube_angular (a x : Spatial) :
    (spatialHessianMatrix (fun y => ⟪a, y⟫_ℝ ^ 3) x).trace = 6 * ‖a‖ ^ 2 * ⟪a, x⟫_ℝ := by
  let L := innerSL ℝ a
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hFirst : fderiv ℝ (fun y : Spatial => (L y) ^ 3) = fun y => (3 * (L y) ^ 2) • L := by
    funext y
    rw [(L.hasFDerivAt.pow 3).fderiv]
    norm_num [nsmul_eq_mul]
  have hD := (((L.hasFDerivAt (x := x)).pow 2).const_mul (3 : ℝ)).fun_smul (hasFDerivAt_const L x)
  have hTerm (i : Fin 3) : fderiv ℝ (fderiv ℝ (fun y : Spatial => (L y) ^ 3)) x (b i) (b i) =
      (6 * L x) * (L (b i)) ^ 2 := by
    rw [hFirst, hD.fderiv]
    simp [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
    ring
  have hNorm : ∑ i, (L (b i)) ^ 2 = ‖a‖ ^ 2 := by
    simp only [L, b, innerSL_apply, EuclideanSpace.inner_basisFun_real,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change (spatialHessianMatrix (fun y : Spatial => (L y) ^ 3) x).trace = _
  change (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fun y : Spatial => (L y) ^ 3)) x (b i) (b i)) = _
  simp only [hTerm]
  rw [← Finset.mul_sum, hNorm]
  change 6 * ⟪a, x⟫_ℝ * ‖a‖ ^ 2 = _
  ring

local notation "CubicCoordinates" => Fin 3 × Fin 3 × Fin 3
local notation "ZonalCubicIndices" => CubicCoordinates × Fin 7

private theorem cubic_polynomial_eq_angular_coordinate_sum (C : SpatialSymmetricCubic) (x : Spatial) :
    C.polynomial x = ∑ I : CubicCoordinates, C.slice I.1 I.2.1 I.2.2 * (x I.1 * x I.2.1 * x I.2.2) := by
  have h (i : Fin 3) (j k : Fin 3) := C.slice_symm i j k
  simp only [SpatialSymmetricCubic.polynomial, SpatialSymmetricCubic.slicePolynomial, spatialQuadratic,
    Fintype.sum_prod_type, Fin.sum_univ_three]
  rw [h 0 1 0, h 0 2 0, h 0 2 1, h 1 1 0, h 1 2 0, h 1 2 1, h 2 1 0, h 2 2 0, h 2 2 1]
  ring

set_option maxHeartbeats 3000000 in
/-- Finite real polarization represents every trace-free spatial cubic
as a signed sum of physical zonal octupole polynomials. -/
theorem spatialSymmetricCubic_exists_zonalOctupoleExpansion (C : SpatialSymmetricCubic)
    (hC : C.Tracefree) :
    ∃ (z : ZonalCubicIndices → Spatial) (c : ZonalCubicIndices → ℝ),
      C.polynomial = fun x => ∑ i, c i * rankOneOctupolePolynomial (z i) x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let site (i j k : Fin 3) : Fin 7 → Spatial :=
    ![b i + b j + b k, b i + b j, b i + b k, b j + b k, b i, b j, b k]
  let sign : Fin 7 → ℝ := ![1, -1, -1, -1, 1, 1, 1]
  let z (I : ZonalCubicIndices) := site I.1.1 I.1.2.1 I.1.2.2 I.2
  let c (I : ZonalCubicIndices) := (C.slice I.1.1 I.1.2.1 I.1.2.2 / 6) * sign I.2
  have hCube : C.polynomial = fun x => ∑ i, c i * ⟪z i, x⟫_ℝ ^ 3 := by
    funext x
    rw [cubic_polynomial_eq_angular_coordinate_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro I _
    have hb (i : Fin 3) : ⟪b i, x⟫_ℝ = x i := by
      rw [real_inner_comm]
      exact EuclideanSpace.inner_basisFun_real (ι := Fin 3) x i
    simp only [c, z, site, sign, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      inner_add_left, hb]
    ring
  have hTrace (x : Spatial) := C.trace_spatialHessianMatrix_polynomial hC x
  have hV (x : Spatial) : ∑ i, c i * (‖z i‖ ^ 2 * ⟪z i, x⟫_ℝ) = 0 := by
    have hSmooth (i : ZonalCubicIndices) : ContDiff ℝ 2 (fun y : Spatial => ⟪z i, y⟫_ℝ ^ 3) :=
      (innerSL ℝ (z i)).contDiff.pow 3
    have hTraceX := hTrace x
    rw [hCube, trace_spatialHessianMatrix_sum_angular Finset.univ _
      (fun i => contDiff_const.mul (hSmooth i))] at hTraceX
    simp only [trace_spatialHessianMatrix_const_mul (hSmooth _).contDiffAt, trace_inner_cube_angular] at hTraceX
    have h := calc
      6 * (∑ i, c i * (‖z i‖ ^ 2 * ⟪z i, x⟫_ℝ)) =
          ∑ i, c i * (6 * ‖z i‖ ^ 2 * ⟪z i, x⟫_ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := hTraceX
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  refine ⟨z, fun i => (2 / 5 : ℝ) * c i, ?_⟩
  funext x
  calc
    C.polynomial x = (∑ i, c i * ⟪z i, x⟫_ℝ ^ 3) -
        ((3 / 5 : ℝ) * ‖x‖ ^ 2) * (∑ i, c i * (‖z i‖ ^ 2 * ⟪z i, x⟫_ℝ)) := by
      rw [congrFun hCube x, hV, mul_zero, sub_zero]
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold rankOneOctupolePolynomial
      ring

namespace SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

/-- The rank-(3,1) zonal term has eigenvalue (14/3) under the weighted
product rotation operator. -/
def zonalOctupoleDipole_flowEigenfunction (e a b : Spatial) (he : ‖e‖ = 1) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3)
      (fun U : Frames => zonalOctupoleDipoleKernel e (toIsometry U.1 a, toIsometry U.2 b)) := by
  by_cases h : a = 0 ∨ b = 0
  · have hZero (U : Frames) : zonalOctupoleDipoleKernel e (toIsometry U.1 a, toIsometry U.2 b) = 0 := by
      rcases h with rfl | rfl <;> simp [zonalOctupoleDipoleKernel, coulombQuarticDipoleFactor]
    refine ⟨0, 0, ?_, fun _ => continuous_const, fun _ => continuous_const, ?_, ?_, ?_⟩
    · simpa only [hZero] using (continuous_const : Continuous (fun _ : Frames => (0 : ℝ)))
    · intro k U
      simpa only [hZero, Pi.zero_apply] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · intro k U
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · intro U
      simp [hZero]
  · push_neg at h
    have hEig := biharmonicDirectional_flowEigenfunction (n := 3) (m := 1)
      (zonalOctupoleDipoleKernel e) (contDiff_zonalOctupoleDipoleKernel e)
      (zonalOctupoleDipoleKernel_source_smul e) (fun a b t _ => zonalOctupoleDipoleKernel_target_smul e a b t)
      (fun a b => trace_zonalOctupoleDipoleKernel_source e b a he)
      (trace_zonalOctupoleDipoleKernel_target e) a b h.1 h.2
    convert hEig using 1
    norm_num

end SpatialSO3

end Isomerization
