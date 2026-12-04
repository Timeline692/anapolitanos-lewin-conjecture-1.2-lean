import Isomerization.FragmentTranslationGeometry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

local notation "End" => Spatial →L[ℝ] Spatial

/-- The dependence of the spatial differential on the fragment displacements,
with the identity term removed. -/
def fragmentTranslationDifferentialVariation (r : ℝ) (c : ι → Spatial) (z : Spatial) :
    (ι → Spatial) →L[ℝ] End :=
  ∑ a, ((ContinuousLinearMap.smulRightL ℝ Spatial Spatial)
    (fderiv ℝ (fragmentTranslationCutoff r (c a)) z)).comp (ContinuousLinearMap.proj a)

theorem fragmentTranslationDifferentialVariation_apply (r : ℝ) (c y : ι → Spatial) (z : Spatial) :
    fragmentTranslationDifferentialVariation r c z y =
      fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End) := by
  rw [fderiv_fragmentTranslationMap]
  change _ = ContinuousLinearMap.id ℝ Spatial + _ - ContinuousLinearMap.id ℝ Spatial
  rw [add_comm, add_sub_cancel_right]
  simp only [fragmentTranslationDifferentialVariation, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rfl

theorem exists_fragmentTranslationDifferentialVariation_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c h : ι → Spatial) (z : Spatial),
      ‖fragmentTranslationDifferentialVariation r c z h‖ ≤ C / r * ∑ a, ‖h a‖ := by
  obtain ⟨C, hC, hBound⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := ι)
  refine ⟨C, hC, fun r hr c h z => ?_⟩
  rw [fragmentTranslationDifferentialVariation_apply]
  exact hBound r hr c h z

theorem fderiv_fragmentTranslationMap_on_displacement_line (r : ℝ) (c y h : ι → Spatial)
    (z : Spatial) (t : ℝ) :
    fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z =
      fderiv ℝ (fragmentTranslationMap r c y) z + t • fragmentTranslationDifferentialVariation r c z h := by
  let L := fragmentTranslationDifferentialVariation r c z
  have hF (v : ι → Spatial) : fderiv ℝ (fragmentTranslationMap r c v) z = 1 + L v := by
    rw [fragmentTranslationDifferentialVariation_apply, add_comm, sub_add_cancel]
  rw [hF, hF, map_add, map_smul, add_assoc]

private def realAdjointCLM : End →L[ℝ] End where
  toLinearMap :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun a b => map_add (ContinuousLinearMap.adjoint (𝕜 := ℝ)) a b
      map_smul' := fun t a => by
        simpa only [starRingEnd_apply, star_trivial] using
          map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℝ)) t a }
  cont := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Spatial) (F := Spatial)).continuous

private theorem norm_realAdjointCLM (a : End) : ‖realAdjointCLM a‖ = ‖a‖ :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Spatial) (F := Spatial)).norm_map a

theorem isUnit_of_half_close_to_one {a : End} (ha : ‖a - 1‖ ≤ 1 / 2) : IsUnit a := by
  have hn : ‖1 - a‖ < 1 := by
    rw [norm_sub_rev]
    exact ha.trans_lt (by norm_num)
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hn

private theorem norm_inverse_of_half_close_to_one {a : End} (ha : ‖a - 1‖ ≤ 1 / 2) :
    ‖Ring.inverse a‖ ≤ 2 := by
  let p := Ring.inverse a
  have hp : p * a = 1 := Ring.inverse_mul_cancel a (isUnit_of_half_close_to_one ha)
  have hDecomp : p = 1 - p * (a - 1) := by
    rw [mul_sub, mul_one, hp, sub_sub_cancel]
  have hTri := norm_sub_le (1 : End) (p * (a - 1))
  rw [← hDecomp] at hTri
  have hProd : ‖p * (a - 1)‖ ≤ ‖p‖ * (1 / 2 : ℝ) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hOne : ‖(1 : End)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith only [hTri, hProd, hOne]

private def affineInverse (a b : End) (t : ℝ) : End := Ring.inverse (a + t • b)

private def affineInverseSlope (a b : End) (t : ℝ) : End :=
  -(affineInverse a b t * b * affineInverse a b t)

private def affineInverseCurvature (a b : End) (t : ℝ) : End :=
  -(affineInverseSlope a b t * b * affineInverse a b t + affineInverse a b t * b * affineInverseSlope a b t)

private theorem hasDerivAt_affineInverse (a b : End) (t : ℝ) (h : IsUnit (a + t • b)) :
    HasDerivAt (affineInverse a b) (affineInverseSlope a b t) t := by
  obtain ⟨u, hu⟩ := h
  have hDiff := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hDiff
  have hAff : HasDerivAt (fun q : ℝ => a + q • b) b t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const b).const_add a
  have hp : affineInverse a b t = (↑u⁻¹ : End) := by
    rw [affineInverse, ← hu, Ring.inverse_unit]
  simpa only [affineInverseSlope, hp, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
    using hDiff.comp_hasDerivAt t hAff

private theorem hasDerivAt_affineInverseSlope (a b : End) (t : ℝ) (h : IsUnit (a + t • b)) :
    HasDerivAt (affineInverseSlope a b) (affineInverseCurvature a b t) t := by
  have hP := hasDerivAt_affineInverse a b t h
  exact ((hP.mul_const b).fun_mul hP).neg

private def affineMetric (a b : End) (t : ℝ) : End :=
  affineInverse a b t * realAdjointCLM (affineInverse a b t)

private def affineMetricSlope (a b : End) (t : ℝ) : End :=
  affineInverseSlope a b t * realAdjointCLM (affineInverse a b t) +
    affineInverse a b t * realAdjointCLM (affineInverseSlope a b t)

private def affineMetricCurvature (a b : End) (t : ℝ) : End :=
  (affineInverseCurvature a b t * realAdjointCLM (affineInverse a b t) +
    affineInverseSlope a b t * realAdjointCLM (affineInverseSlope a b t)) +
  (affineInverseSlope a b t * realAdjointCLM (affineInverseSlope a b t) +
    affineInverse a b t * realAdjointCLM (affineInverseCurvature a b t))

private theorem hasDerivAt_affineMetric (a b : End) (t : ℝ) (h : IsUnit (a + t • b)) :
    HasDerivAt (affineMetric a b) (affineMetricSlope a b t) t := by
  have hP := hasDerivAt_affineInverse a b t h
  exact hP.fun_mul (realAdjointCLM.hasFDerivAt.comp_hasDerivAt t hP)

private theorem hasDerivAt_deriv_affineMetric (a b : End) (t : ℝ) (h : IsUnit (a + t • b)) :
    HasDerivAt (deriv (affineMetric a b)) (affineMetricCurvature a b t) t := by
  have hP := hasDerivAt_affineInverse a b t h
  have hS := hasDerivAt_affineInverseSlope a b t h
  have hDeriv := (hS.fun_mul (realAdjointCLM.hasFDerivAt.comp_hasDerivAt t hP)).add
    (hP.fun_mul (realAdjointCLM.hasFDerivAt.comp_hasDerivAt t hS))
  have hAt : ∀ᶠ q in 𝓝 t, IsUnit (a + q • b) := by
    have hCont : Continuous (fun q : ℝ => a + q • b) := continuous_const.add (continuous_id.smul continuous_const)
    exact hCont.continuousAt.eventually (Units.isOpen.mem_nhds h)
  have hEq : deriv (affineMetric a b) =ᶠ[𝓝 t] affineMetricSlope a b :=
    hAt.mono fun q hq => (hasDerivAt_affineMetric a b q hq).deriv
  exact hDeriv.congr_of_eventuallyEq hEq

private theorem norm_affineMetric_derivatives_at_zero_le (a b : End) (ha : ‖a - 1‖ ≤ 1 / 2) :
    ‖deriv (affineMetric a b) 0‖ ≤ 16 * ‖b‖ ∧
      ‖deriv (deriv (affineMetric a b)) 0‖ ≤ 96 * ‖b‖ ^ 2 := by
  let p := affineInverse a b 0
  let s := affineInverseSlope a b 0
  let q := affineInverseCurvature a b 0
  have hZero : a + (0 : ℝ) • b = a := by
    apply ContinuousLinearMap.ext
    intro v
    change a v + (0 : ℝ) • b v = a v
    rw [zero_smul, add_zero]
  have hUnit : IsUnit (a + (0 : ℝ) • b) := hZero.symm ▸ isUnit_of_half_close_to_one ha
  have hp : ‖p‖ ≤ 2 := by simpa only [p, affineInverse, hZero] using norm_inverse_of_half_close_to_one ha
  have hs : ‖s‖ ≤ 4 * ‖b‖ := by
    calc
      _ = ‖p * b * p‖ := norm_neg _
      _ ≤ (2 * ‖b‖) * 2 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ hp (norm_nonneg _) (by positivity))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
      _ = _ := by ring
  have hpMul (x : End) {B : ℝ} (hx : ‖x‖ ≤ B) : ‖x * p‖ ≤ B * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hx hp (norm_nonneg _) ((norm_nonneg _).trans hx))
  have hbMul (x : End) {B : ℝ} (hx : ‖x‖ ≤ B) : ‖x * b‖ ≤ B * ‖b‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hq : ‖q‖ ≤ 16 * ‖b‖ ^ 2 := by
    change ‖-(s * b * p + p * b * s)‖ ≤ _
    rw [norm_neg]
    have hOther : ‖p * b * s‖ ≤ (2 * ‖b‖) * (4 * ‖b‖) :=
      (norm_mul_le _ _).trans (mul_le_mul (hbMul _ hp) hs (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hpMul _ (hbMul _ hs)) hOther).trans_eq (by ring))
  have hTerm (u v : End) {U V : ℝ} (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) :
      ‖u * realAdjointCLM v‖ ≤ U * V := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_realAdjointCLM]
    exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  constructor
  · rw [(hasDerivAt_affineMetric a b 0 hUnit).deriv]
    change ‖s * realAdjointCLM p + p * realAdjointCLM s‖ ≤ _
    exact (norm_add_le _ _).trans ((add_le_add (hTerm _ _ hs hp) (hTerm _ _ hp hs)).trans_eq (by ring))
  · rw [(hasDerivAt_deriv_affineMetric a b 0 hUnit).deriv]
    change ‖(q * realAdjointCLM p + s * realAdjointCLM s) +
      (s * realAdjointCLM s + p * realAdjointCLM q)‖ ≤ _
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    exact (add_le_add (add_le_add (hTerm _ _ hq hp) (hTerm _ _ hs hs))
      (add_le_add (hTerm _ _ hs hs) (hTerm _ _ hp hq))).trans_eq (by ring)

/-- The exact kinetic metric in reference coordinates, represented as a real
operator on the electron direction space. -/
def fragmentTranslationKineticMetric (r : ℝ) (c y : ι → Spatial) (z : Spatial) : End :=
  let p := Ring.inverse (fderiv ℝ (fragmentTranslationMap r c y) z)
  p * realAdjointCLM p

/-- The ring inverse in the metric agrees with the inverse of the actual
linear equivalence representing the spatial differential. -/
theorem fragmentTranslationKineticMetric_eq_inverse_adjoint (r : ℝ) (c y : ι → Spatial) (z : Spatial)
    (A : Spatial ≃L[ℝ] Spatial)
    (hA : (A : End) = fderiv ℝ (fragmentTranslationMap r c y) z) :
    fragmentTranslationKineticMetric r c y z =
      (A.symm : End) * ContinuousLinearMap.adjoint (A.symm : End) := by
  unfold fragmentTranslationKineticMetric
  have hu : ((A.toUnit : Endˣ) : End) = (A : End) := rfl
  rw [← hA, ← hu, Ring.inverse_unit]
  rfl

private theorem fragmentTranslationKineticMetric_eq_one_of_fderiv (r : ℝ) (c y : ι → Spatial) (z : Spatial)
    (hA : fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial) :
    fragmentTranslationKineticMetric r c y z = 1 := by
  rw [fragmentTranslationKineticMetric, hA]
  change Ring.inverse (1 : End) * realAdjointCLM (Ring.inverse (1 : End)) = 1
  rw [Ring.inverse_one, one_mul]
  exact ContinuousLinearMap.adjoint_id

/-- The metric is independent of the displacement on every rigid fragment core. -/
theorem fragmentTranslationKineticMetric_eq_one_on_core (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (a : ι) (z : Spatial) (hz : dist z (c a) < r / 8) :
    fragmentTranslationKineticMetric r c y z = 1 :=
  fragmentTranslationKineticMetric_eq_one_of_fderiv r c y z
    (fderiv_fragmentTranslationMap_eq_on_core r hr c y hsep a z hz)

/-- Off the closed cutoff balls the kinetic metric is also independent of the displacement. -/
theorem fragmentTranslationKineticMetric_eq_one_outside (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (z : Spatial) (hz : ∀ a, r / 4 < dist z (c a)) : fragmentTranslationKineticMetric r c y z = 1 :=
  fragmentTranslationKineticMetric_eq_one_of_fderiv r c y z
    (fderiv_fragmentTranslationMap_eq_outside r hr c y z hz)

theorem contDiffAt_fragmentTranslationKineticMetric_parameter (r : ℝ) (c y : ι → Spatial) (z : Spatial)
    (hA : IsUnit (fderiv ℝ (fragmentTranslationMap r c y) z)) :
    ContDiffAt ℝ ∞ (fun y' : ι → Spatial => fragmentTranslationKineticMetric r c y' z) y := by
  let L := fragmentTranslationDifferentialVariation r c z
  have hF : (fun y' : ι → Spatial => fderiv ℝ (fragmentTranslationMap r c y') z) = fun y' => 1 + L y' := by
    funext y'
    dsimp only [L]
    rw [fragmentTranslationDifferentialVariation_apply, add_comm, sub_add_cancel]
  obtain ⟨u, hu⟩ := hA
  have hMatrix : ContDiffAt ℝ ∞ (fun y' : ι → Spatial => fderiv ℝ (fragmentTranslationMap r c y') z) y := by
    rw [hF]
    exact (contDiff_const.add L.contDiff).contDiffAt
  have hInverse : ContDiffAt ℝ ∞ (Ring.inverse : End → End) (fderiv ℝ (fragmentTranslationMap r c y) z) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hP := hInverse.comp y hMatrix
  exact hP.mul (realAdjointCLM.contDiff.contDiffAt.comp y hP)

/-- The exact inverse-differential metric is uniformly bounded when the
differential is within one half of the identity in operator norm. -/
theorem norm_fragmentTranslationKineticMetric_le_four (r : ℝ) (c y : ι → Spatial)
    (z : Spatial) (hA : ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2) :
    ‖fragmentTranslationKineticMetric r c y z‖ ≤ 4 := by
  unfold fragmentTranslationKineticMetric
  refine (norm_mul_le _ _).trans ?_
  rw [norm_realAdjointCLM]
  have hP := norm_inverse_of_half_close_to_one hA
  exact (mul_le_mul hP hP (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

/-- The exact kinetic metric varies smoothly along displacement lines at
every invertible spatial differential. -/
theorem contDiffAt_fragmentTranslationKineticMetric_displacement_line (r : ℝ)
    (c y h : ι → Spatial) (z : Spatial) (t : ℝ)
    (hA : IsUnit (fderiv ℝ (fragmentTranslationMap r c (y + t • h)) z)) :
    ContDiffAt ℝ ∞ (fun s : ℝ => fragmentTranslationKineticMetric r c (y + s • h) z) t :=
  (contDiffAt_fragmentTranslationKineticMetric_parameter r c (y + t • h) z hA).comp t
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt)

private theorem fragmentTranslationKineticMetric_on_displacement_line (r : ℝ) (c y h : ι → Spatial)
    (z : Spatial) :
    (fun t : ℝ => fragmentTranslationKineticMetric r c (y + t • h) z) =
      affineMetric (fderiv ℝ (fragmentTranslationMap r c y) z) (fragmentTranslationDifferentialVariation r c z h) := by
  funext t
  simp only [fragmentTranslationKineticMetric, affineMetric, affineInverse,
    fderiv_fragmentTranslationMap_on_displacement_line]

/-- First and second displacement derivatives of the exact kinetic metric
have inverse-radius and inverse-square-radius bounds. The same constant
works for all centres and electron positions, including the transition annuli. -/
theorem exists_fragmentTranslationKineticMetric_parameter_deriv_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial) (z : Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      let M := fun t : ℝ => fragmentTranslationKineticMetric r c (y + t • h) z
      ‖deriv M 0‖ ≤ 16 * (C / r * ∑ a, ‖h a‖) ∧
        ‖deriv (deriv M) 0‖ ≤ 96 * (C / r * ∑ a, ‖h a‖) ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := exists_fragmentTranslationDifferentialVariation_norm_le (ι := ι)
  refine ⟨C, hC, fun r hr c y h z hSmall => ?_⟩
  dsimp only
  rw [fragmentTranslationKineticMetric_on_displacement_line]
  have hy : ‖fderiv ℝ (fragmentTranslationMap r c y) z - (1 : End)‖ ≤ 1 / 2 := by
    rw [← fragmentTranslationDifferentialVariation_apply]
    refine (hBound r hr c y z).trans ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans_eq ?_)
    field_simp
  obtain ⟨hFirst, hSecond⟩ := norm_affineMetric_derivatives_at_zero_le _ _ hy
  have hb := hBound r hr c h z
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_left hb (by norm_num)),
    hSecond.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num))⟩

end Isomerization
