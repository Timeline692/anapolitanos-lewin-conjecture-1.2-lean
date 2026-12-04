import Isomerization.AngularAnalyticComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise Topology

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private def frameEntries (W : Frames) : M × M := (W.1.val, W.2.val)

private theorem continuous_frameEntries : Continuous frameEntries :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- Positive rotations about the three coordinate axes. -/
def coordinatePlaneRotation (i : Fin 3) (t : ℝ) : SpatialSO3 :=
  if i = 0 then planeRotation 1 2 (by decide) t
  else if i = 1 then planeRotation 2 0 (by decide) t
  else planeRotation 0 1 (by decide) t

private def coordinateIndicator (i j : Fin 3) : ℝ := if i = j then 1 else 0

set_option maxHeartbeats 600000 in
theorem quadrupoleAverageRotation_coordinate (i : Fin 3) (t : ℝ) :
    quadrupoleAverageRotation (Sum.inl i, true) t = coordinatePlaneRotation i t := by
  apply Subtype.ext
  let u := coordinateIndicator i
  let P : M := fun a b => u a * u b
  let J : M := !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]
  change (Real.cos t • (1 : M) + (1 - Real.cos t) • P + Real.sin t • J : M) =
      (coordinatePlaneRotation i t).val
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [coordinatePlaneRotation, planeRotation_val, planeMatrix, P, J, u, coordinateIndicator,
      Matrix.one_apply, Fin.ext_iff, Matrix.cons_val_two]

@[simp] theorem coordinatePlaneRotation_zero (i : Fin 3) : coordinatePlaneRotation i 0 = 1 := by
  rw [← quadrupoleAverageRotation_coordinate, quadrupoleAverageRotation_zero]

private def coordinatePlaneTangent (i : Fin 3) : M :=
  if i = 0 then planeTangent 1 2
  else if i = 1 then planeTangent 2 0
  else planeTangent 0 1

private theorem skew_decomposition (A : M) (hA : Aᵀ = -A) :
    A = A 2 1 • coordinatePlaneTangent 0 + A 0 2 • coordinatePlaneTangent 1 +
      A 1 0 • coordinatePlaneTangent 2 := by
  have hf (i j : Fin 3) : A j i = -A i j :=
    congrArg (fun B : M => B i j) hA
  have hd (i : Fin 3) : A i i = 0 := by linarith only [hf i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinatePlaneTangent, planeTangent, Matrix.single, Matrix.smul_apply,
      Fin.ext_iff, hd] <;>
      first | rfl | exact hf 1 0 | exact hf 0 2 | exact hf 2 1

private theorem hasDerivAt_planeMatrix_zero (i j : Fin 3) (hij : i ≠ j) :
    HasDerivAt (planeMatrix i j) (planeTangent i j) 0 := by
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  simp only [planeMatrix, planeTangent, Matrix.sub_apply, Matrix.single]
  by_cases h : a = b
  · subst b
    by_cases h' : a = i ∨ a = j
    · simpa [h', and_comm] using Real.hasDerivAt_cos (0 : ℝ)
    · simpa [h', and_comm] using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  · by_cases h₁ : a = j ∧ b = i
    · rcases h₁ with ⟨rfl, rfl⟩
      simpa [hij, hij.symm] using Real.hasDerivAt_sin (0 : ℝ)
    · by_cases h₂ : a = i ∧ b = j
      · rcases h₂ with ⟨rfl, rfl⟩
        simpa [hij, hij.symm] using (Real.hasDerivAt_sin (0 : ℝ)).neg
      · have h₁' : ¬ (j = a ∧ i = b) := fun hh => h₁ ⟨hh.1.symm, hh.2.symm⟩
        have h₂' : ¬ (i = a ∧ j = b) := fun hh => h₂ ⟨hh.1.symm, hh.2.symm⟩
        simpa [h, h₁, h₂, h₁', h₂'] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private theorem hasDerivAt_matrix_product {F G : ℝ → M} {A B : M} {t : ℝ}
    (hF : HasDerivAt F A t) (hG : HasDerivAt G B t) :
    HasDerivAt (fun x => F x * G x) (A * G t + F t * B) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hF' (k : Fin 3) : HasDerivAt (fun x => F x i k) (A i k) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hF i) k
  have hG' (k : Fin 3) : HasDerivAt (fun x => G x k j) (B k j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hG k) j
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hF' k).mul (hG' k))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

private theorem hasDerivAt_coordinatePlaneRotation_mul (i : Fin 3) (U : SpatialSO3) :
    HasDerivAt (fun t => (coordinatePlaneRotation i t * U).val)
      (coordinatePlaneTangent i * U.val) 0 := by
  have h (a b : Fin 3) (hab : a ≠ b) : HasDerivAt
      (fun t => (planeRotation a b hab t * U).val) (planeTangent a b * U.val) 0 := by
    have h' := hasDerivAt_matrix_product (hasDerivAt_planeMatrix_zero a b hab)
      (hasDerivAt_const (0 : ℝ) U.val)
    simpa only [mul_zero, add_zero] using h'
  fin_cases i
  · simpa [coordinatePlaneRotation, coordinatePlaneTangent, Fin.ext_iff] using h 1 2 (by decide)
  · simpa [coordinatePlaneRotation, coordinatePlaneTangent, Fin.ext_iff] using h 2 0 (by decide)
  · simpa [coordinatePlaneRotation, coordinatePlaneTangent, Fin.ext_iff] using h 0 1 (by decide)

/-- A differentiable arc of rotation matrices has velocity given by left
multiplication by a skew matrix. -/
private theorem rotation_velocity_skew {F : ℝ → SpatialSO3} {A : M} {t : ℝ}
    (hA : HasDerivAt (fun x => (F x).val) A t) :
    ∃ K : M, Kᵀ = -K ∧ A = K * (F t).val := by
  let W := (F t).val
  have ho (x : ℝ) : (F x).val ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (F x).property).1
  have hoLeft (x : ℝ) : (F x).val * (F x).valᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (ho x)
  have hoRight : Wᵀ * W = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (ho t)
  have ht : HasDerivAt (fun x => (F x).valᵀ) Aᵀ t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i
  have hh := hasDerivAt_matrix_product hA ht
  have hc : HasDerivAt (fun _ : ℝ => (1 : M)) (A * Wᵀ + W * Aᵀ) t := by
    convert hh using 1
    funext x
    exact (hoLeft x).symm
  have ha : A * Wᵀ + W * Aᵀ = 0 := hc.unique (hasDerivAt_const t (1 : M))
  refine ⟨A * Wᵀ, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, eq_neg_iff_add_eq_zero, add_comm]
    exact ha
  · rw [mul_assoc, hoRight, mul_one]

private theorem ambientDifferential_zero_on_velocity (df : M × M →L[ℝ] ℝ)
    (W : Frames)
    (hLeft : ∀ i, df (coordinatePlaneTangent i * W.1.val, 0) = 0)
    (hRight : ∀ i, df (0, coordinatePlaneTangent i * W.2.val) = 0)
    (K J : M) (hK : Kᵀ = -K) (hJ : Jᵀ = -J) :
    df (K * W.1.val, J * W.2.val) = 0 := by
  have hLK : df (K * W.1.val, 0) = 0 := by
    rw [skew_decomposition K hK, add_mul, add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hEq : (((K 2 1) • (coordinatePlaneTangent 0 * W.1.val) +
          (K 0 2) • (coordinatePlaneTangent 1 * W.1.val) +
          (K 1 0) • (coordinatePlaneTangent 2 * W.1.val)), (0 : M)) =
        (K 2 1) • ((coordinatePlaneTangent 0 * W.1.val), (0 : M)) +
          (K 0 2) • ((coordinatePlaneTangent 1 * W.1.val), (0 : M)) +
          (K 1 0) • ((coordinatePlaneTangent 2 * W.1.val), (0 : M)) := by
      simp
    simp only [hEq, map_add, map_smul, hLeft, smul_zero, add_zero]
  have hRJ : df (0, J * W.2.val) = 0 := by
    rw [skew_decomposition J hJ, add_mul, add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
    have hEq : ((0 : M), ((J 2 1) • (coordinatePlaneTangent 0 * W.2.val) +
          (J 0 2) • (coordinatePlaneTangent 1 * W.2.val) +
          (J 1 0) • (coordinatePlaneTangent 2 * W.2.val))) =
        (J 2 1) • ((0 : M), (coordinatePlaneTangent 0 * W.2.val)) +
          (J 0 2) • ((0 : M), (coordinatePlaneTangent 1 * W.2.val)) +
          (J 1 0) • ((0 : M), (coordinatePlaneTangent 2 * W.2.val)) := by
      simp
    simp only [hEq, map_add, map_smul, hRight, smul_zero, add_zero]
  have hEq : (K * W.1.val, J * W.2.val) =
      (K * W.1.val, (0 : M)) + ((0 : M), J * W.2.val) := by simp
  simp only [hEq, map_add, hLK, hRJ, add_zero]

private def ratioArc (S U : SpatialSO3) (a t : ℝ) : SpatialSO3 :=
  S * quadrupoleAverageRotation (Sum.inl 2, true) (a * t) * S⁻¹ * U

private theorem continuous_ratioArc (S U : SpatialSO3) (a : ℝ) : Continuous (ratioArc S U a) :=
  ((continuous_const.mul ((continuous_quadrupoleAverageRotation _).comp
    (continuous_const.mul continuous_id))).mul continuous_const).mul continuous_const

private theorem analyticAt_ratioArc (S U : SpatialSO3) (a t : ℝ) :
    AnalyticAt ℝ (fun s => (ratioArc S U a s).val) t := by
  apply AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  change AnalyticAt ℝ (fun s => (S.val *
    (quadrupoleAverageRotation (Sum.inl 2, true) (a * s)).val * (S⁻¹).val * U.val) i j) t
  refine analyticAt_mul_entries (B := fun _ => U.val)
    (fun b c => ?_) (fun _ _ => analyticAt_const) i j
  refine analyticAt_mul_entries (B := fun _ => (S⁻¹).val)
    (fun d e => ?_) (fun _ _ => analyticAt_const) b c
  exact analyticAt_mul_entries (A := fun _ => S.val) (fun _ _ => analyticAt_const)
    (fun p q => (analyticAt_quadrupoleAverageRotation_entry (Sum.inl 2, true) p q (a * t)).comp
      (analyticAt_const.mul analyticAt_id)) d e

set_option maxHeartbeats 1200000 in
/-- Six coordinate angular derivatives suffice for the proportionality
case. Full support upgrades almost-everywhere vanishing on an open set
to pointwise vanishing. A short initial piece of the analytic rotation
arc then determines the proportionality at every pair of frames. -/
theorem negativeProportional_on_frames_of_angular_quotient_deriv_ae
    [MeasurableSpace Frames] (ν : Measure Frames) [ν.IsOpenPosMeasure]
    {s : Set Frames} (hs : IsOpen s) (H P : M × M → ℝ)
    (hH : AnalyticOnNhd ℝ H univ) (hP : AnalyticOnNhd ℝ P univ)
    (U : Frames) (hU : U ∈ s) (hHU : H (U.1.val, U.2.val) < 0)
    (hPos : ∀ W ∈ s, 0 < P (W.1.val, W.2.val))
    (hDeriv : ∀ᵐ W ∂ν.restrict s, ∀ i : Fin 3,
      HasDerivAt (fun t =>
        H ((coordinatePlaneRotation i t * W.1).val, W.2.val) /
          P ((coordinatePlaneRotation i t * W.1).val, W.2.val)) 0 0 ∧
      HasDerivAt (fun t =>
        H (W.1.val, (coordinatePlaneRotation i t * W.2).val) /
          P (W.1.val, (coordinatePlaneRotation i t * W.2).val)) 0 0)
    [OpensMeasurableSpace Frames] :
    ∃ c : ℝ, c < 0 ∧ ∀ W : Frames, H (W.1.val, W.2.val) = c * P (W.1.val, W.2.val) := by
  let R (Q : M × M) := H Q / P Q
  have hRA (W : Frames) (hW : W ∈ s) : AnalyticAt ℝ R (frameEntries W) :=
    (hH _ (mem_univ _)).div (hP _ (mem_univ _)) (hPos W hW).ne'
  have hAE : ∀ᵐ W ∂ν.restrict s, ∀ i : Fin 3,
      fderiv ℝ R (frameEntries W) (coordinatePlaneTangent i * W.1.val, 0) = 0 ∧
        fderiv ℝ R (frameEntries W) (0, coordinatePlaneTangent i * W.2.val) = 0 := by
    filter_upwards [ae_restrict_mem hs.measurableSet, hDeriv] with W hW hd i
    have hLeft := (hasDerivAt_coordinatePlaneRotation_mul i W.1).prodMk
      (hasDerivAt_const (0 : ℝ) W.2.val)
    have hRight := (hasDerivAt_const (0 : ℝ) W.1.val).prodMk
      (hasDerivAt_coordinatePlaneRotation_mul i W.2)
    have hEqL : ((coordinatePlaneRotation i 0 * W.1).val, W.2.val) = frameEntries W := by
      simp [frameEntries]
    have hEqR : (W.1.val, (coordinatePlaneRotation i 0 * W.2).val) = frameEntries W := by
      simp [frameEntries]
    have hf := (hRA W hW).differentiableAt.hasFDerivAt
    exact ⟨(hf.comp_hasDerivAt_of_eq 0 hLeft hEqL.symm).unique (hd i).1,
      (hf.comp_hasDerivAt_of_eq 0 hRight hEqR.symm).unique (hd i).2⟩
  have hDiffCont : ContinuousOn (fun W => fderiv ℝ R (frameEntries W)) s :=
    fun W hW => ContinuousAt.continuousWithinAt
      ((hRA W hW).fderiv.continuousAt.comp continuous_frameEntries.continuousAt)
  have hLeft (i : Fin 3) (W : Frames) (hW : W ∈ s) :
      fderiv ℝ R (frameEntries W) (coordinatePlaneTangent i * W.1.val, 0) = 0 := by
    have hCont : Continuous (fun W : Frames => (coordinatePlaneTangent i * W.1.val, (0 : M))) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_const
    exact Measure.eqOn_open_of_ae_eq (hAE.mono fun _ h => (h i).1) hs
      (hDiffCont.clm_apply hCont.continuousOn) continuousOn_const hW
  have hRight (i : Fin 3) (W : Frames) (hW : W ∈ s) :
      fderiv ℝ R (frameEntries W) (0, coordinatePlaneTangent i * W.2.val) = 0 := by
    have hCont : Continuous (fun W : Frames => ((0 : M), coordinatePlaneTangent i * W.2.val)) :=
      continuous_const.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
    exact Measure.eqOn_open_of_ae_eq (hAE.mono fun _ h => (h i).2) hs
      (hDiffCont.clm_apply hCont.continuousOn) continuousOn_const hW
  refine ⟨R (frameEntries U), div_neg_of_neg_of_pos hHU (hPos U hU), ?_⟩
  intro W
  obtain ⟨S, a, ha⟩ := exists_conj_planeRotation (W.1 * U.1⁻¹)
  obtain ⟨T, b, hb⟩ := exists_conj_planeRotation (W.2 * U.2⁻¹)
  let γ (t : ℝ) : Frames := (ratioArc S U.1 a t, ratioArc T U.2 b t)
  have hγ₀ : γ 0 = U := by simp [γ, ratioArc]
  have hγ₁ : γ 1 = W := by
    simp [γ, ratioArc, quadrupoleAverageRotation_third, ha, hb]
  have hCont : Continuous γ := (continuous_ratioArc S U.1 a).prodMk (continuous_ratioArc T U.2 b)
  have hNear : γ ⁻¹' s ∈ 𝓝 (0 : ℝ) :=
    hCont.continuousAt.preimage_mem_nhds (hs.mem_nhds (hγ₀.symm ▸ hU))
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let Γ (t : ℝ) := frameEntries (γ t)
  have hΓ (t : ℝ) : AnalyticAt ℝ Γ t :=
    (analyticAt_ratioArc S U.1 a t).prod (analyticAt_ratioArc T U.2 b t)
  have hZero (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) δ) : HasDerivAt (R ∘ Γ) 0 t := by
    have ht' : γ t ∈ s := hBall ht
    have hD₁ := (analyticAt_ratioArc S U.1 a t).differentiableAt.hasDerivAt
    have hD₂ := (analyticAt_ratioArc T U.2 b t).differentiableAt.hasDerivAt
    obtain ⟨K, hK, hK'⟩ := rotation_velocity_skew hD₁
    obtain ⟨J, hJ, hJ'⟩ := rotation_velocity_skew hD₂
    have hPair := hD₁.prodMk hD₂
    have hComp := (hRA (γ t) ht').differentiableAt.hasFDerivAt.comp_hasDerivAt t hPair
    refine hComp.congr_deriv ?_
    rw [hK', hJ']
    exact ambientDifferential_zero_on_velocity _ (γ t) (fun i => hLeft i (γ t) ht')
      (fun i => hRight i (γ t) ht') K J hK hJ
  have hConst (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) δ) : R (Γ t) = R (frameEntries U) := by
    have hh := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun x hx => (hZero x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hZero x hx).deriv) ht (Metric.mem_ball_self hδ)
    simpa only [Function.comp_apply, Γ, hγ₀] using hh
  let c := R (frameEntries U)
  have hHΓ : AnalyticOnNhd ℝ (H ∘ Γ) univ :=
    fun t _ => (hH _ (mem_univ _)).comp (hΓ t)
  have hPΓ : AnalyticOnNhd ℝ (fun t => c * P (Γ t)) univ :=
    fun t _ => analyticAt_const.mul ((hP _ (mem_univ _)).comp (hΓ t))
  have hLocal : H ∘ Γ =ᶠ[𝓝 (0 : ℝ)] fun t => c * P (Γ t) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact (div_eq_iff (hPos (γ t) (hBall ht)).ne').mp (hConst t ht)
  have hEnd := congrFun (hHΓ.eq_of_eventuallyEq hPΓ hLocal) 1
  simpa only [Function.comp_apply, Γ, hγ₁, frameEntries] using hEnd

end Isomerization.SpatialSO3
