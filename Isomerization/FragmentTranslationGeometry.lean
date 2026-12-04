import Isomerization.BallPartition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The cutoff translating one fragment, with inner and outer radii `r / 8`
and `r / 4` from its centre. -/
def fragmentTranslationCutoff (r : ℝ) (c : Spatial) : Spatial → ℝ :=
  ballPartition (r / 8) c false

/-- The coordinate map that translates every inner fragment ball rigidly. -/
def fragmentTranslationMap (r : ℝ) (c y : ι → Spatial) (z : Spatial) : Spatial :=
  z + ∑ a, fragmentTranslationCutoff r (c a) z • y a

theorem contDiff_fragmentTranslationMap (r : ℝ) (c y : ι → Spatial) :
    ContDiff ℝ ∞ (fragmentTranslationMap r c y) :=
  contDiff_id.add (ContDiff.sum fun a _ => (ballPartition_smooth _ (c a) false).smul contDiff_const)

theorem fderiv_fragmentTranslationMap (r : ℝ) (c y : ι → Spatial) (z : Spatial) :
    fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial +
      ∑ a, (fderiv ℝ (fragmentTranslationCutoff r (c a)) z).smulRight (y a) := by
  have h (a : ι) : HasFDerivAt (fun x => fragmentTranslationCutoff r (c a) x • y a)
      ((fderiv ℝ (fragmentTranslationCutoff r (c a)) z).smulRight (y a)) z :=
    (((ballPartition_smooth _ (c a) false).differentiable (by simp) z).hasFDerivAt.smul_const (y a))
  exact ((hasFDerivAt_id z).add (HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ => h a))).fderiv

private theorem exists_fragmentTranslationCutoff_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ c z : Spatial, ‖fderiv ℝ (fragmentTranslationCutoff r c) z‖ ≤ C / r := by
  obtain ⟨K, hK, hBound⟩ := ballPartition_directional_square_sum_le
  refine ⟨8 * (1 + Real.sqrt K), by positivity, fun r hr c z => ?_⟩
  have hr' : 0 < r / 8 := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hSingle : (fderiv ℝ (fragmentTranslationCutoff r c) z v) ^ 2 ≤
      ∑ b : Bool, (fderiv ℝ (ballPartition (r / 8) c b) z v) ^ 2 := by
    unfold fragmentTranslationCutoff
    exact Finset.single_le_sum (fun b _ => sq_nonneg (fderiv ℝ (ballPartition (r / 8) c b) z v))
      (Finset.mem_univ false)
  have hSmall := hSingle.trans (hBound hr' c z v)
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  have hSq : K / (r / 8) ^ 2 * ‖v‖ ^ 2 = (8 * Real.sqrt K / r * ‖v‖) ^ 2 := by
    simp only [mul_pow, div_pow, Real.sq_sqrt hK]
    field_simp
  rw [hSq] at hSmall
  refine hSmall.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  exact div_le_div_of_nonneg_right (by linarith only) hr.le

/-- A centre-independent inverse-scale bound on the derivative of the
displacement, with the total size of the fragment translations explicit. -/
theorem exists_fragmentTranslationMap_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial) (z : Spatial),
      ‖fderiv ℝ (fragmentTranslationMap r c y) z - ContinuousLinearMap.id ℝ Spatial‖ ≤
        C / r * ∑ a, ‖y a‖ := by
  obtain ⟨C, hC, hBound⟩ := exists_fragmentTranslationCutoff_fderiv_bound
  refine ⟨C, hC, fun r hr c y z => ?_⟩
  rw [fderiv_fragmentTranslationMap, add_comm, add_sub_cancel_right, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_right (hBound r hr (c a) z) (norm_nonneg _)

/-- The coordinate map acts as `z ↦ z + y a` on the full core of fragment `a`. -/
theorem fragmentTranslationMap_eq_on_core (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (a : ι) (z : Spatial)
    (hz : dist z (c a) ≤ r / 8) : fragmentTranslationMap r c y z = z + y a := by
  classical
  have hr' : 0 < r / 8 := by positivity
  have hn (b : ι) (hb : b ≠ a) : 2 * (r / 8) ≤ dist z (c b) := by
    have h := (hsep a b hb.symm).trans (dist_triangle (c a) z (c b))
    rw [dist_comm (c a) z] at h
    linarith only [h, hz, hr]
  have hsum : ∑ b, fragmentTranslationCutoff r (c b) z • y b = y a := by
    rw [Finset.sum_eq_single a]
    · rw [fragmentTranslationCutoff, (ballPartition_on_inner hr' hz).1, one_smul]
    · intro b _ hb
      rw [fragmentTranslationCutoff, (ballPartition_on_outer hr' (hn b hb)).1, zero_smul]
    · simp
  rw [fragmentTranslationMap, hsum]

/-- The Jacobian is exactly the identity in each open fragment core. -/
theorem fderiv_fragmentTranslationMap_eq_on_core (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (a : ι) (z : Spatial)
    (hz : dist z (c a) < r / 8) :
    fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial := by
  have h : fragmentTranslationMap r c y =ᶠ[𝓝 z] fun w => w + y a := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hz)] with w hw
    exact fragmentTranslationMap_eq_on_core r hr c y hsep a w (mem_ball.mp hw).le
  rw [h.fderiv_eq]
  exact ((hasFDerivAt_id z).add_const (y a)).fderiv

/-- The Euclidean volume factor is one on each rigid fragment core. -/
theorem fragmentTranslationMap_jacobian_eq_one_on_core (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (a : ι) (z : Spatial)
    (hz : dist z (c a) < r / 8) : (fderiv ℝ (fragmentTranslationMap r c y) z).det = 1 := by
  rw [fderiv_fragmentTranslationMap_eq_on_core r hr c y hsep a z hz]
  exact LinearMap.det_id

/-- The inverse acts as the reverse rigid translation on every translated core. -/
theorem fragmentTranslationMap_symm_eq_on_translated_core (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (H : Spatial ≃ₜ Spatial)
    (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y) (a : ι) (z : Spatial)
    (hz : dist z (c a + y a) ≤ r / 8) : H.symm z = z - y a := by
  have hCore : dist (z - y a) (c a) ≤ r / 8 := by
    rw [← dist_add_right (z - y a) (c a) (y a), sub_add_cancel]
    exact hz
  apply H.injective
  rw [H.apply_symm_apply, hH, fragmentTranslationMap_eq_on_core r hr c y hsep a _ hCore,
    sub_add_cancel]

/-- Away from all outer balls the coordinate map leaves the point fixed. -/
theorem fragmentTranslationMap_eq_outside (r : ℝ) (hr : 0 < r) (c y : ι → Spatial) (z : Spatial)
    (hz : ∀ a, r / 4 ≤ dist z (c a)) : fragmentTranslationMap r c y z = z := by
  have hr' : 0 < r / 8 := by positivity
  have h (a : ι) : fragmentTranslationCutoff r (c a) z = 0 :=
    (ballPartition_on_outer hr' (by linarith only [hz a])).1
  simp [fragmentTranslationMap, h]

/-- The Jacobian is the identity outside the closed outer fragment balls. -/
theorem fderiv_fragmentTranslationMap_eq_outside (r : ℝ) (hr : 0 < r) (c y : ι → Spatial) (z : Spatial)
    (hz : ∀ a, r / 4 < dist z (c a)) :
    fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial := by
  let U := ⋂ a : ι, {x : Spatial | r / 4 < dist x (c a)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const
    (continuous_id.dist continuous_const)
  have h : fragmentTranslationMap r c y =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds (mem_iInter.mpr hz)] with w hw
    exact fragmentTranslationMap_eq_outside r hr c y w fun a => ((mem_iInter.mp hw) a).le
  rw [h.fderiv_eq]
  exact (hasFDerivAt_id z).fderiv

private theorem approximates_identity_of_small_lipschitz (g : Spatial → Spatial)
    (hg : LipschitzWith (1 / 2) g) :
    ApproximatesLinearOn (fun z => z + g z) (ContinuousLinearMap.id ℝ Spatial) univ (1 / 2) := by
  intro z _ w _
  change ‖z + g z - (w + g w) - (z - w)‖ ≤ _
  rw [show z + g z - (w + g w) - (z - w) = g z - g w from by abel, ← dist_eq_norm, ← dist_eq_norm]
  exact hg.dist_le_mul z w

private theorem small_perturbation_refl_condition :
    (1 / 2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ Spatial).symm : Spatial →L[ℝ] Spatial)‖₊⁻¹ := by
  change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ Spatial‖₊⁻¹
  rw [ContinuousLinearMap.nnnorm_id, inv_one]
  norm_num

private theorem small_derivative_perturbation_equiv (A : Spatial →L[ℝ] Spatial)
    (hA : ‖A - ContinuousLinearMap.id ℝ Spatial‖ ≤ 1 / 2) :
    ∃ T : Spatial ≃L[ℝ] Spatial, (T : Spatial →L[ℝ] Spatial) = A := by
  let L := A - ContinuousLinearMap.id ℝ Spatial
  have hL : LipschitzWith (1 / 2) L := L.lipschitz.weaken (by exact_mod_cast hA)
  have hF : (fun z : Spatial => z + L z) = A := by
    funext z
    simp [L]
  have hApprox := approximates_identity_of_small_lipschitz L hL
  rw [hF] at hApprox
  let hI : Subsingleton Spatial ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ Spatial).symm : Spatial →L[ℝ] Spatial)‖₊⁻¹ :=
    Or.inr small_perturbation_refl_condition
  have hInj : Injective A := injective_iff_injOn_univ.mpr
    (hApprox.injOn (f' := ContinuousLinearEquiv.refl ℝ Spatial) hI)
  have hSurj : Surjective A := hApprox.surjective (f' := ContinuousLinearEquiv.refl ℝ Spatial) hI
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj), rfl⟩

private theorem det_pos_of_small_derivative_perturbation (A : Spatial →L[ℝ] Spatial)
    (hA : ‖A - ContinuousLinearMap.id ℝ Spatial‖ ≤ 1 / 2) : 0 < A.det := by
  let I := ContinuousLinearMap.id ℝ Spatial
  let P (t : ℝ) := I + t • (A - I)
  let d (t : ℝ) := (P t).det
  have hd : Continuous d := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hd₀ : d 0 = 1 := by
    have hP₀ : P 0 = I := by
      apply ContinuousLinearMap.ext
      intro x
      change I x + (0 : ℝ) • ((A - I) x) = I x
      rw [zero_smul, add_zero]
    simpa only [d, hP₀] using (LinearMap.det_id (A := ℝ) (M := Spatial))
  have hd₁ : d 1 = A.det := by
    change (I + (1 : ℝ) • (A - I)).det = A.det
    rw [one_smul, add_comm, sub_add_cancel]
  by_contra! h
  have hz : 0 ∈ Icc (d 1) (d 0) := ⟨by rwa [hd₁], by rw [hd₀]; norm_num⟩
  obtain ⟨t, ht, ht₀⟩ := (intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hd.continuousOn) hz
  have hP : ‖P t - I‖ ≤ 1 / 2 := by
    rw [show P t - I = t • (A - I) from by dsimp only [P]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hA
  obtain ⟨T, hT⟩ := small_derivative_perturbation_equiv (P t) hP
  have hDet : (T : Spatial →L[ℝ] Spatial).det ≠ 0 := by
    have hUnit := Units.ne_zero (LinearEquiv.det T.toLinearEquiv)
    rw [LinearEquiv.coe_det] at hUnit
    exact hUnit
  exact hDet (by simpa only [d, ← hT] using ht₀)

/-- The Jacobian of every sufficiently small fragment translation is positive. -/
theorem exists_fragmentTranslationMap_jacobian_pos :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) → ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det := by
  obtain ⟨C, hC, hBound⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := ι)
  refine ⟨C, hC, fun r hr c y hy z => det_pos_of_small_derivative_perturbation _ ?_⟩
  refine (hBound r hr c y z).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  field_simp

private theorem contDiff_symm_of_invertible_fderiv (H : Spatial ≃ₜ Spatial)
    (hH : ContDiff ℝ ∞ (H : Spatial → Spatial))
    (hJac : ∀ z, ∃ T : Spatial ≃L[ℝ] Spatial, (T : Spatial →L[ℝ] Spatial) = fderiv ℝ H z) :
    ContDiff ℝ ∞ (H.symm : Spatial → Spatial) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := H.symm z
  have hp : H p = z := H.apply_symm_apply z
  obtain ⟨T, hT⟩ := hJac p
  have hDeriv : HasFDerivAt H (T : Spatial →L[ℝ] Spatial) p := by
    rw [hT]
    exact ((hH.differentiable (by simp)) p).hasFDerivAt
  have hSmooth : ContDiffAt ℝ ∞ H p := hH.contDiffAt
  have hOne : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  rw [← hp]
  apply (hSmooth.to_localInverse hDeriv hOne).congr_of_eventuallyEq
  exact (hSmooth.hasStrictFDerivAt' hDeriv hOne).localInverse_unique
    (Eventually.of_forall H.symm_apply_apply)

private theorem exists_smoothHomeomorph_of_small_fderiv (F : Spatial → Spatial)
    (hF : ContDiff ℝ ∞ F) (hD : ∀ z, ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ Spatial‖ ≤ 1 / 2) :
    ∃ H : Spatial ≃ₜ Spatial, (H : Spatial → Spatial) = F ∧
      ContDiff ℝ ∞ (H : Spatial → Spatial) ∧ ContDiff ℝ ∞ (H.symm : Spatial → Spatial) ∧
      LipschitzWith (3 / 2) H ∧ LipschitzWith 2 H.symm ∧
      ∀ z, ∃ T : Spatial ≃L[ℝ] Spatial, (T : Spatial →L[ℝ] Spatial) = fderiv ℝ H z := by
  let G (z : Spatial) := F z - z
  have hG : ContDiff ℝ ∞ G := hF.sub contDiff_id
  have hDG (z : Spatial) : fderiv ℝ G z = fderiv ℝ F z - ContinuousLinearMap.id ℝ Spatial :=
    (((hF.differentiable (by simp) z).hasFDerivAt).sub (hasFDerivAt_id z)).fderiv
  have hLip : LipschitzWith (1 / 2) G := lipschitzWith_of_nnnorm_fderiv_le (hG.differentiable (by simp))
    (fun z => by
      have hz := hD z
      rw [← hDG z] at hz
      exact_mod_cast hz)
  have hFG : F = fun z => z + G z := by
    funext z
    dsimp only [G]
    abel
  have hApprox : ApproximatesLinearOn F (ContinuousLinearMap.id ℝ Spatial) univ (1 / 2) := by
    rw [hFG]
    exact approximates_identity_of_small_lipschitz G hLip
  have hAnti : AntilipschitzWith 2 F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro z w
    have hApprox' := hApprox z (mem_univ _) w (mem_univ _)
    simp only [ContinuousLinearMap.id_apply] at hApprox'
    have hh := norm_sub_le (F z - F w) (F z - F w - (z - w))
    rw [show F z - F w - (F z - F w - (z - w)) = z - w from by abel] at hh
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    norm_num at hApprox'
    linarith only [hh, hApprox']
  have hSurj : Surjective F := hApprox.surjective (f' := ContinuousLinearEquiv.refl ℝ Spatial)
    (Or.inr small_perturbation_refl_condition)
  let E := Equiv.ofBijective F ⟨hAnti.injective, hSurj⟩
  have hInvLip : LipschitzWith 2 E.symm := hAnti.to_rightInverse E.apply_symm_apply
  let H : Spatial ≃ₜ Spatial := ⟨E, hF.continuous, hInvLip.continuous⟩
  have hJac (z : Spatial) : ∃ T : Spatial ≃L[ℝ] Spatial, (T : Spatial →L[ℝ] Spatial) = fderiv ℝ H z :=
    small_derivative_perturbation_equiv _ (hD z)
  refine ⟨H, rfl, hF, contDiff_symm_of_invertible_fderiv H hF hJac, ?_, hInvLip, hJac⟩
  change LipschitzWith (3 / 2) F
  rw [hFG]
  exact (LipschitzWith.id.add hLip).weaken (by norm_num)

/-- Small fragment translations give a globally bi-Lipschitz smooth change of
coordinates, with a smooth inverse and an invertible Jacobian at every point. -/
theorem exists_fragmentTranslationMap_smoothHomeomorph :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∃ H : Spatial ≃ₜ Spatial,
        (H : Spatial → Spatial) = fragmentTranslationMap r c y ∧
        ContDiff ℝ ∞ (H : Spatial → Spatial) ∧ ContDiff ℝ ∞ (H.symm : Spatial → Spatial) ∧
        LipschitzWith (3 / 2) H ∧ LipschitzWith 2 H.symm ∧
        ∀ z, ∃ T : Spatial ≃L[ℝ] Spatial, (T : Spatial →L[ℝ] Spatial) = fderiv ℝ H z := by
  obtain ⟨C, hC, hBound⟩ := exists_fragmentTranslationMap_fderiv_bound (ι := ι)
  refine ⟨C, hC, fun r hr c y hy => ?_⟩
  refine exists_smoothHomeomorph_of_small_fderiv _ (contDiff_fragmentTranslationMap r c y) fun z => ?_
  refine (hBound r hr c y z).trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  field_simp

end Isomerization
