import Isomerization.SpatialHessianMatrix
import Isomerization.ExteriorRadialHessian
import Mathlib.Analysis.Calculus.Deriv.Inv

open Filter
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Adding two local smooth functions adds their Hessian entries. -/
theorem twice_fderiv_add_apply {f g : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (u v : V) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v + fderiv ℝ (fderiv ℝ g) x u v := by
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hg' := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hEq : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact fderiv_add (hyf.differentiableAt (by norm_num)) (hyg.differentiableAt (by norm_num))
  rw [hEq.fderiv_eq, fderiv_add hf' hg']
  rfl

/-- The real, normalized two-state Rayleigh expression for a linear
variation of a unit state in a mass-orthogonal direction. -/
def normalizedTranslationRayleigh (a b c : V → ℝ) (L : V →L[ℝ] ℝ) (mass : ℝ) (y : V) : ℝ :=
  (a y + 2 * L y * b y + (L y) ^ 2 * c y) / (1 + mass * (L y) ^ 2)

theorem normalizedTranslationRayleigh_at_zero (a b c : V → ℝ) (L : V →L[ℝ] ℝ) (mass : ℝ) :
    normalizedTranslationRayleigh a b c L mass 0 = a 0 := by
  simp [normalizedTranslationRayleigh]

theorem contDiffAt_normalizedTranslationRayleigh {a b c : V → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) (hc : ContDiffAt ℝ 2 c 0)
    (L : V →L[ℝ] ℝ) (mass : ℝ) :
    ContDiffAt ℝ 2 (normalizedTranslationRayleigh a b c L mass) 0 := by
  have hL : ContDiffAt ℝ 2 (fun x => L x) 0 := L.contDiff.contDiffAt
  exact ((ha.add ((contDiffAt_const.mul hL).mul hb)).add ((hL.pow 2).mul hc)).div
    (contDiffAt_const.add (contDiffAt_const.mul (hL.pow 2))) (by simp)

/-- The second variation at the reference configuration, including the
exact normalization correction from the mass of the perturbing state. -/
theorem twice_fderiv_normalizedTranslationRayleigh_zero {a b c : V → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) (hc : ContDiffAt ℝ 2 c 0)
    (L : V →L[ℝ] ℝ) {mass : ℝ} (hm : 0 ≤ mass) (u v : V) :
    fderiv ℝ (fderiv ℝ (normalizedTranslationRayleigh a b c L mass)) 0 u v =
      fderiv ℝ (fderiv ℝ a) 0 u v +
        2 * L u * fderiv ℝ b 0 v + 2 * L v * fderiv ℝ b 0 u +
        2 * L u * L v * (c 0 - mass * a 0) := by
  let M : V →L[ℝ] ℝ := (2 : ℝ) • L
  let square (y : V) := L y * L y
  let den (y : V) := 1 + mass * square y
  let bN (y : V) := b y / den y
  let cN (y : V) := (c y - mass * a y) / den y
  have hDen0 : den 0 = 1 := by simp [den, square]
  have hDenPos (y : V) : 0 < den y :=
    (zero_lt_one : (0 : ℝ) < 1).trans_le (le_add_of_nonneg_right (mul_nonneg hm (mul_self_nonneg _)))
  have hEq : normalizedTranslationRayleigh a b c L mass =
      fun y => a y + M y * bN y + square y * cN y := by
    funext y
    dsimp only [normalizedTranslationRayleigh, M, ContinuousLinearMap.smul_apply,
      smul_eq_mul, bN, cN]
    simp only [pow_two]
    change (a y + 2 * L y * b y + square y * c y) / den y =
      a y + 2 * L y * (b y / den y) + square y * ((c y - mass * a y) / den y)
    field_simp [(hDenPos y).ne']
    dsimp only [den, square]
    ring
  have hL : ContDiffAt ℝ 2 (fun y => L y) 0 := L.contDiff.contDiffAt
  have hM : ContDiffAt ℝ 2 (fun y => M y) 0 := M.contDiff.contDiffAt
  have hSq : ContDiffAt ℝ 2 square 0 := hL.mul hL
  have hDen : ContDiffAt ℝ 2 den 0 := contDiffAt_const.add (contDiffAt_const.mul hSq)
  have hbN : ContDiffAt ℝ 2 bN 0 := hb.div hDen (by rw [hDen0]; exact one_ne_zero)
  have hcN : ContDiffAt ℝ 2 cN 0 :=
    (hc.sub (contDiffAt_const.mul ha)).div hDen (by rw [hDen0]; exact one_ne_zero)
  have hdL : fderiv ℝ (fun y => L y) = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  have hdM : fderiv ℝ (fun y => M y) = fun _ => M := funext fun _ => M.hasFDerivAt.fderiv
  have hdM2 : fderiv ℝ (fun _ : V => M) (0 : V) = 0 := by simp
  have hAt : HasFDerivAt (fun y => L y) L (0 : V) := L.hasFDerivAt
  have hSqD : HasFDerivAt square (0 : V →L[ℝ] ℝ) (0 : V) := by
    simpa only [map_zero, zero_smul, zero_add] using
      hAt.mul hAt
  have hDenD : HasFDerivAt den (0 : V →L[ℝ] ℝ) (0 : V) := by
    have hConst : HasFDerivAt (fun _ : V => (1 : ℝ)) (0 : V →L[ℝ] ℝ) (0 : V) :=
      hasFDerivAt_const (1 : ℝ) (0 : V)
    simpa only [smul_zero, add_zero] using hConst.add (hSqD.const_mul mass)
  have hInvD : HasFDerivAt (fun y => (den y)⁻¹) (0 : V →L[ℝ] ℝ) (0 : V) := by
    have hn : den 0 ≠ 0 := by rw [hDen0]; exact one_ne_zero
    simpa only [ContinuousLinearMap.comp_zero] using (hasFDerivAt_inv hn).comp (0 : V) hDenD
  have hbND : fderiv ℝ bN 0 = fderiv ℝ b 0 := by
    have h := ((hb.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hInvD).fderiv
    simpa only [bN, div_eq_mul_inv, hDen0, inv_one, smul_zero, one_smul, zero_add] using h
  have hSqDD : fderiv ℝ (fderiv ℝ square) 0 u v = 2 * L u * L v := by
    change fderiv ℝ (fderiv ℝ (fun y => L y * L y)) 0 u v = _
    rw [fderiv_fderiv_mul_apply_of_contDiffAt hL hL u v, hdL, map_zero, zero_mul, zero_add]
    ring
  rw [hEq, twice_fderiv_add_apply (ha.add (hM.mul hbN)) (hSq.mul hcN),
    twice_fderiv_add_apply ha (hM.mul hbN), fderiv_fderiv_mul_apply_of_contDiffAt hM hbN,
    fderiv_fderiv_mul_apply_of_contDiffAt hSq hcN, hdM, hdM2, hbND, hSqDD, hSqD.fderiv]
  simp only [ContinuousLinearMap.zero_apply, map_zero, square, mul_zero, zero_mul, add_zero,
    zero_add, cN, hDen0, div_one, M, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

end Calculus

section Trace

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "axis" => EuclideanSpace.basisFun ι ℝ

/-- Euclidean trace of the translation Hessian in the fragment displacement
coordinates, with the radial mixing direction normalized to unit length. -/
theorem trace_normalizedTranslationRayleigh_zero {a b c : V → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) (hc : ContDiffAt ℝ 2 c 0)
    (e : V) (he : ‖e‖ = 1) (t : ℝ) {mass : ℝ} (hm : 0 ≤ mass) :
    let L : V →L[ℝ] ℝ := (-t) • innerSL ℝ e
    let J := normalizedTranslationRayleigh a b c L mass
    (∑ i, fderiv ℝ (fderiv ℝ J) 0 (axis i) (axis i)) =
      (∑ i, fderiv ℝ (fderiv ℝ a) 0 (axis i) (axis i)) -
        4 * t * fderiv ℝ b 0 e + 2 * t ^ 2 * (c 0 - mass * a 0) := by
  intro L J
  let f := fderiv ℝ b 0
  let B := axis
  let w (i : ι) := B.repr e i
  have hL (i : ι) : L (axis i) = -t * w i := by
    change -t * ⟪e, axis i⟫_ℝ = _
    rw [real_inner_comm]
    exact congrArg (fun x : ℝ => -t * x) (B.repr_apply_apply e i).symm
  have hSum : ∑ i, w i * f (axis i) = f e := by
    calc
      _ = f (∑ i, w i • axis i) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = _ := congrArg f (B.sum_repr e)
  have hSq : ∑ i, w i ^ 2 = 1 := by
    have hNorm := B.repr.norm_map e
    calc
      _ = ‖B.repr e‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [w, Real.norm_eq_abs, sq_abs]
      _ = _ := by rw [hNorm, he, one_pow]
  have hTerm (i : ι) : fderiv ℝ (fderiv ℝ J) 0 (axis i) (axis i) =
      fderiv ℝ (fderiv ℝ a) 0 (axis i) (axis i) +
        (-4 * t) * (w i * f (axis i)) + (2 * t ^ 2 * (c 0 - mass * a 0)) * w i ^ 2 := by
    rw [twice_fderiv_normalizedTranslationRayleigh_zero ha hb hc L hm, hL]
    dsimp only [f]
    ring
  simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, hSum, hSq, mul_one]
  dsimp only [f]
  ring

end Trace

end Isomerization
