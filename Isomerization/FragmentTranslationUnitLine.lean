import Isomerization.GroundFragmentTranslationExit
import Mathlib.Analysis.Calculus.Deriv.CompMul

open scoped BigOperators

noncomputable section
namespace Isomerization

private theorem iteratedDeriv_two_comp_mul_at_zero (f : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => f (c * t)) 0 = c ^ 2 * iteratedDeriv 2 f 0 := by
  have hFirst : deriv (fun t : ℝ => f (c * t)) = fun t => c * deriv f (c * t) :=
    funext fun t => by simpa only [smul_eq_mul] using deriv_comp_mul_left c f t
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst, deriv_const_mul_field,
    deriv_comp_mul_left c (deriv f) 0, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  simp only [mul_zero, smul_eq_mul]
  ring

/-- A fragment displacement with total block norm at most two and strictly
negative line curvature gives a unit direction retaining a quarter of
the original negative curvature bound. -/
theorem exists_unit_fragmentDisplacement_of_line_secondDerivative_le
    {ι : Type*} [Fintype ι] (f : (ι → Spatial) → ℝ) (h : ι → Spatial)
    (hNorm : (∑ a, ‖h a‖) ≤ 2) {γ : ℝ} (hγ : 0 < γ)
    (hC₂ : ContDiffAt ℝ 2 (fun t : ℝ => f (t • h)) 0)
    (hSecond : iteratedDeriv 2 (fun t : ℝ => f (t • h)) 0 ≤ -γ) :
    ∃ v : FragmentDisplacements ι, ‖v‖ = 1 ∧
      ContDiffAt ℝ 2 (fun t : ℝ => f (fragmentBlockDisplacement (t • v))) 0 ∧
      iteratedDeriv 2 (fun t : ℝ => f (fragmentBlockDisplacement (t • v))) 0 ≤ -γ / 4 := by
  let w : FragmentDisplacements ι := WithLp.toLp 2 (fun i => h i.1 i.2)
  have hBlock (t : ℝ) : fragmentBlockDisplacement (t • w) = t • h := by
    funext a
    ext k
    rfl
  have hW : w ≠ 0 := by
    intro hw
    have hh : h = (0 : ι → Spatial) := by
      have he := hBlock 1
      simpa only [one_smul, hw] using he.symm
    have hConst : (fun t : ℝ => f (t • h)) = fun _ : ℝ => f 0 := by simp only [hh, smul_zero]
    rw [hConst, iteratedDeriv_succ (n := 1), iteratedDeriv_one, deriv_const', deriv_const] at hSecond
    linarith only [hγ, hSecond]
  have hWPos : 0 < ‖w‖ := norm_pos_iff.mpr hW
  have hSq : ‖w‖ ^ 2 = ∑ a, ‖h a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [w, PiLp.toLp_apply, EuclideanSpace.norm_sq_eq]
  have hWNorm : ‖w‖ ≤ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [hSq]
    exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hNorm 2)
  let c : ℝ := ‖w‖⁻¹
  let v := c • w
  have hUnit : ‖v‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hWPos.le), inv_mul_cancel₀ hWPos.ne']
  let F (t : ℝ) := f (t • h)
  have hLine : (fun t : ℝ => f (fragmentBlockDisplacement (t • v))) = fun t => F (c * t) := by
    funext t
    dsimp only [v, F]
    rw [smul_smul, mul_comm t c, hBlock]
  have hTime : ContDiffAt ℝ 2 (fun t : ℝ => c * t) 0 :=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hC₂' : ContDiffAt ℝ 2 F ((fun t : ℝ => c * t) 0) := by
    simpa only [mul_zero] using hC₂
  have hc : (1 / 2 : ℝ) ≤ c := by
    simpa only [c, one_div] using one_div_le_one_div_of_le hWPos hWNorm
  have hc₂ : (1 / 4 : ℝ) ≤ c ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) hc 2]
  refine ⟨v, hUnit, hLine.symm ▸ hC₂'.comp 0 hTime, ?_⟩
  rw [hLine, iteratedDeriv_two_comp_mul_at_zero]
  calc
    c ^ 2 * iteratedDeriv 2 F 0 ≤ c ^ 2 * -γ := mul_le_mul_of_nonneg_left hSecond (sq_nonneg c)
    _ ≤ (1 / 4 : ℝ) * -γ := mul_le_mul_of_nonpos_right hc₂ (neg_nonpos.mpr hγ.le)
    _ = -γ / 4 := by ring

end Isomerization
