import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

private def unitBallBump : ContDiffBump (0 : Spatial) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def unitBallAngle (x : Spatial) : ℝ :=
  (Real.pi / 2) * unitBallBump x

private def unitBallCutoff : Bool → Spatial → ℝ
  | false => Real.sin ∘ unitBallAngle
  | true => Real.cos ∘ unitBallAngle

private theorem unitBallCutoff_smooth (b : Bool) :
    ContDiff ℝ ∞ (unitBallCutoff b) := by
  have h : ContDiff ℝ ∞ unitBallAngle := contDiff_const.mul unitBallBump.contDiff
  cases b
  · exact Real.contDiff_sin.comp h
  · exact Real.contDiff_cos.comp h

/-- A real quadratic partition for a ball with inner radius R and outer
radius 2R. The false cutoff is the inside one. -/
def ballPartition (R : ℝ) (c : Spatial) (b : Bool) : Spatial → ℝ :=
  unitBallCutoff b ∘ (fun x : Spatial => R⁻¹ • (x - c))

theorem ballPartition_smooth (R : ℝ) (c : Spatial) (b : Bool) :
    ContDiff ℝ ∞ (ballPartition R c b) :=
  (unitBallCutoff_smooth b).comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem ballPartition_square_sum (R : ℝ) (c x : Spatial) :
    ∑ b : Bool, ballPartition R c b x ^ 2 = 1 := by
  rw [Fintype.sum_bool, add_comm]
  exact Real.sin_sq_add_cos_sq _

private theorem norm_rescale_ball {R : ℝ} (hR : 0 < R) (c x : Spatial) :
    ‖R⁻¹ • (x - c)‖ = dist x c / R := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hR).le,
    ← dist_eq_norm_sub, inv_mul_eq_div]

theorem ballPartition_on_inner {R : ℝ} (hR : 0 < R) {c x : Spatial}
    (hx : dist x c ≤ R) :
    ballPartition R c false x = 1 ∧ ballPartition R c true x = 0 := by
  have h : R⁻¹ • (x - c) ∈ closedBall (0 : Spatial) unitBallBump.rIn := by
    rw [mem_closedBall, dist_zero_right, norm_rescale_ball hR c x]
    change dist x c / R ≤ 1
    exact (div_le_iff₀ hR).2 (by simpa only [one_mul] using hx)
  have hangle : unitBallAngle (R⁻¹ • (x - c)) = Real.pi / 2 := by
    rw [unitBallAngle, unitBallBump.one_of_mem_closedBall h, mul_one]
  change Real.sin (unitBallAngle (R⁻¹ • (x - c))) = 1 ∧
    Real.cos (unitBallAngle (R⁻¹ • (x - c))) = 0
  rw [hangle, Real.sin_pi_div_two, Real.cos_pi_div_two]
  exact ⟨rfl, rfl⟩

theorem ballPartition_on_outer {R : ℝ} (hR : 0 < R) {c x : Spatial}
    (hx : 2 * R ≤ dist x c) :
    ballPartition R c false x = 0 ∧ ballPartition R c true x = 1 := by
  have h : unitBallBump.rOut ≤ dist (R⁻¹ • (x - c)) 0 := by
    rw [dist_zero_right, norm_rescale_ball hR c x]
    exact (le_div_iff₀ hR).2 hx
  have hangle : unitBallAngle (R⁻¹ • (x - c)) = 0 := by
    rw [unitBallAngle, unitBallBump.zero_of_le_dist h, mul_zero]
  change Real.sin (unitBallAngle (R⁻¹ • (x - c))) = 0 ∧
    Real.cos (unitBallAngle (R⁻¹ • (x - c))) = 1
  rw [hangle, Real.sin_zero, Real.cos_zero]
  exact ⟨rfl, rfl⟩

theorem ballPartition_inside_support {R : ℝ} (hR : 0 < R) (c : Spatial) :
    Function.support (ballPartition R c false) ⊆ ball c (2 * R) := by
  intro x hx
  apply mem_ball.mpr
  by_contra! h
  exact hx (ballPartition_on_outer hR h).1

theorem ballPartition_inside_compact {R : ℝ} (hR : 0 < R) (c : Spatial) :
    HasCompactSupport (ballPartition R c false) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (2 * R))
    ((ballPartition_inside_support hR c).trans ball_subset_closedBall)

theorem ballPartition_nonneg (R : ℝ) (c : Spatial) (b : Bool) (x : Spatial) :
    0 ≤ ballPartition R c b x := by
  let y := R⁻¹ • (x - c)
  have hlo : 0 ≤ unitBallAngle y :=
    mul_nonneg (by positivity) (unitBallBump.nonneg' y)
  have hhi : unitBallAngle y ≤ Real.pi / 2 := by
    unfold unitBallAngle
    exact mul_le_of_le_one_right (by positivity) unitBallBump.le_one
  cases b
  · exact Real.sin_nonneg_of_nonneg_of_le_pi hlo (hhi.trans (by linarith [Real.pi_pos]))
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhi⟩

private theorem unitBallCutoff_fderiv_norm_bounded (b : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ (unitBallCutoff b) x‖ ≤ C := by
  let k : ℝ := if b then 1 else 0
  let f (x : Spatial) := unitBallCutoff b x - k
  have hs : HasCompactSupport f := by
    refine unitBallBump.hasCompactSupport.mono ?_
    intro x hx hz
    apply hx
    change unitBallBump x = 0 at hz
    change unitBallCutoff b x - k = 0
    cases b <;> simp [unitBallCutoff, unitBallAngle, k, hz]
  have hcont : Continuous (fderiv ℝ f) :=
    ((unitBallCutoff_smooth b).sub contDiff_const).continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (hs.fderiv ℝ)
  have hCpos : 0 ≤ C := (norm_nonneg (fderiv ℝ f 0)).trans (hC 0)
  refine ⟨C, hCpos, fun x => ?_⟩
  have hD : fderiv ℝ f x = fderiv ℝ (unitBallCutoff b) x := fderiv_sub_const k
  exact hD ▸ hC x

private theorem ballPartition_fderiv_apply (R : ℝ) (c : Spatial) (b : Bool) (x v : Spatial) :
    fderiv ℝ (ballPartition R c b) x v =
      R⁻¹ * fderiv ℝ (unitBallCutoff b) (R⁻¹ • (x - c)) v := by
  let g (x : Spatial) := R⁻¹ • (x - c)
  have hg : HasFDerivAt g (R⁻¹ • ContinuousLinearMap.id ℝ Spatial) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul R⁻¹
  have hf := ((unitBallCutoff_smooth b).differentiable (by simp) (g x)).hasFDerivAt.comp x hg
  change fderiv ℝ (unitBallCutoff b ∘ g) x v = R⁻¹ * fderiv ℝ (unitBallCutoff b) (g x) v
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-- The squared derivatives of the two cutoffs have a uniform inverse-square
bound in any spatial direction. -/
theorem ballPartition_directional_square_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ c x v : Spatial,
      (∑ b : Bool, (fderiv ℝ (ballPartition R c b) x v) ^ 2) ≤ C / R ^ 2 * ‖v‖ ^ 2 := by
  obtain ⟨C₀, hC₀, h₀⟩ := unitBallCutoff_fderiv_norm_bounded false
  obtain ⟨C₁, hC₁, h₁⟩ := unitBallCutoff_fderiv_norm_bounded true
  let M := C₀ + C₁
  have hM : 0 ≤ M := add_nonneg hC₀ hC₁
  have hbound (b : Bool) (y : Spatial) : ‖fderiv ℝ (unitBallCutoff b) y‖ ≤ M := by
    cases b
    · exact (h₀ y).trans (le_add_of_nonneg_right hC₁)
    · exact (h₁ y).trans (le_add_of_nonneg_left hC₀)
  refine ⟨2 * M ^ 2, by positivity, fun {R} _ c x v => ?_⟩
  have hs (b : Bool) : (fderiv ℝ (ballPartition R c b) x v) ^ 2 ≤ M ^ 2 / R ^ 2 * ‖v‖ ^ 2 := by
    let D := fderiv ℝ (unitBallCutoff b) (R⁻¹ • (x - c))
    have hd : |D v| ≤ M * ‖v‖ :=
      (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound b _) (norm_nonneg _))
    calc
      _ = (R⁻¹) ^ 2 * |D v| ^ 2 := by
        rw [ballPartition_fderiv_apply, mul_pow, sq_abs]
      _ ≤ (R⁻¹) ^ 2 * (M * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM (norm_nonneg _))).2 hd) (sq_nonneg _)
      _ = _ := by rw [mul_pow, inv_pow, div_eq_mul_inv]; ring
  calc
    _ ≤ ∑ _ : Bool, M ^ 2 / R ^ 2 * ‖v‖ ^ 2 := Finset.sum_le_sum fun b _ => hs b
    _ = _ := by rw [Fintype.sum_bool, mul_div_assoc]; ring

/-- The one-electron IMS error summed over the three Cartesian directions. -/
theorem ballPartition_gradient_square_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ c x : Spatial,
      (∑ j : Fin 3, ∑ b : Bool,
        (fderiv ℝ (ballPartition R c b) x (EuclideanSpace.single j 1)) ^ 2) ≤ C / R ^ 2 := by
  obtain ⟨C, hC, h⟩ := ballPartition_directional_square_sum_le
  refine ⟨3 * C, by positivity, fun {R} hR c x => ?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, C / R ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [EuclideanSpace.norm_single, norm_one, one_pow, mul_one] using
        h hR c x (EuclideanSpace.single j 1)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_div_assoc]

end Isomerization
