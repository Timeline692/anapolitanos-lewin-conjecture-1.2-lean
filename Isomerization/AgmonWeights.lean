import Isomerization.BallPartition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

private def agmonBump {T : ℝ} (hT : 0 < T) : ContDiffBump (0 : ℝ) where
  rIn := T
  rOut := T + 1
  rIn_pos := hT
  rIn_lt_rOut := by linarith

/-- A smooth exterior cutoff with unit transition width. -/
def agmonCutoff {T : ℝ} (hT : 0 < T) (r : ℝ) : ℝ :=
  1 - agmonBump hT r

theorem agmonCutoff_smooth {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ ∞ (agmonCutoff hT) :=
  contDiff_const.sub (agmonBump hT).contDiff

theorem agmonCutoff_eq_zero {T r : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (h : r ≤ T) :
    agmonCutoff hT r = 0 := by
  have hx : r ∈ closedBall (0 : ℝ) (agmonBump hT).rIn := by
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr]
    exact h
  rw [agmonCutoff, (agmonBump hT).one_of_mem_closedBall hx, sub_self]

theorem agmonCutoff_eq_one {T r : ℝ} (hT : 0 < T) (h : T + 1 ≤ r) :
    agmonCutoff hT r = 1 := by
  have hr : 0 ≤ r := by linarith
  have hx : (agmonBump hT).rOut ≤ dist r 0 := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hr]
    exact h
  rw [agmonCutoff, (agmonBump hT).zero_of_le_dist hx, sub_zero]

theorem agmonCutoff_mem_Icc {T : ℝ} (hT : 0 < T) (r : ℝ) :
    agmonCutoff hT r ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (agmonBump hT).le_one, sub_le_self _ ((agmonBump hT).nonneg' r)⟩

private theorem deriv_agmonCutoff {T : ℝ} (hT : 0 < T) (r : ℝ) :
    deriv (agmonCutoff hT) r = -deriv (agmonBump hT) r := by
  have hc : ContDiff ℝ ∞ (agmonBump hT : ℝ → ℝ) := (agmonBump hT).contDiff
  have h := (hc.differentiable (by simp) r).hasDerivAt
  exact (h.const_sub 1).deriv

private theorem exists_deriv_agmonCutoff_bound {T : ℝ} (hT : 0 < T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r, |deriv (agmonCutoff hT) r| ≤ D := by
  have hc : ContDiff ℝ ∞ (agmonBump hT : ℝ → ℝ) := (agmonBump hT).contDiff
  have hcont : Continuous (deriv (agmonBump hT)) := hc.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := hcont.bounded_above_of_compact_support (agmonBump hT).hasCompactSupport.deriv
  refine ⟨D, (norm_nonneg _).trans (hD 0), fun r => ?_⟩
  rw [deriv_agmonCutoff, abs_neg, ← Real.norm_eq_abs]
  exact hD r

private theorem deriv_agmonCutoff_eq_zero_of_outer {T r : ℝ} (hT : 0 < T) (hr : T + 1 < r) :
    deriv (agmonCutoff hT) r = 0 := by
  have hs : r ∉ tsupport (agmonBump hT : ℝ → ℝ) := by
    rw [(agmonBump hT).tsupport_eq, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact not_le_of_gt hr
  have hzero : deriv (agmonBump hT) r = 0 := by
    by_contra h
    exact hs (support_deriv_subset h)
  rw [deriv_agmonCutoff, hzero, neg_zero]

/-- A bounded smooth approximation of the identity on the nonnegative half-line. -/
def agmonTruncation (k : ℕ) (r : ℝ) : ℝ :=
  ((k : ℝ) + 1) * r / ((k : ℝ) + 1 + r)

private theorem agmonTruncation_denom_pos (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 < (k : ℝ) + 1 + r := by positivity

theorem agmonTruncation_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ agmonTruncation k r := by
  unfold agmonTruncation
  exact div_nonneg (by positivity) (agmonTruncation_denom_pos k hr).le

theorem agmonTruncation_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    agmonTruncation k r ≤ r := by
  unfold agmonTruncation
  apply (div_le_iff₀ (agmonTruncation_denom_pos k hr)).mpr
  nlinarith only [sq_nonneg r]

theorem agmonTruncation_le_radius (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    agmonTruncation k r ≤ (k : ℝ) + 1 := by
  unfold agmonTruncation
  apply (div_le_iff₀ (agmonTruncation_denom_pos k hr)).mpr
  nlinarith only [sq_nonneg ((k : ℝ) + 1)]

private theorem hasDerivAt_agmonTruncation (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (agmonTruncation k) (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1 + r) ^ 2) r := by
  let c : ℝ := (k : ℝ) + 1
  have hi : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id r
  have h := (hi.const_mul c).fun_div (hi.const_add c) (agmonTruncation_denom_pos k hr).ne'
  change HasDerivAt (fun y => c * y / (c + y)) (c ^ 2 / (c + r) ^ 2) r
  convert h using 1
  ring

private theorem agmonTruncation_derivative_mem_Icc (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1 + r) ^ 2 ∈ Icc 0 1 := by
  have hc : 0 ≤ (k : ℝ) + 1 := by positivity
  refine ⟨by positivity, (div_le_iff₀ (sq_pos_of_pos (agmonTruncation_denom_pos k hr))).mpr ?_⟩
  simpa only [one_mul] using pow_le_pow_left₀ hc (le_add_of_nonneg_right hr) 2

theorem agmonTruncation_tendsto {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun k => agmonTruncation k r) atTop (𝓝 r) := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hden : Tendsto (fun k : ℕ => 1 + r * ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hlim : Tendsto (fun k : ℕ => r / (1 + r * ((k : ℝ) + 1)⁻¹)) atTop (𝓝 r) := by
    simpa only [div_one] using tendsto_const_nhds.div hden one_ne_zero
  have heq (k : ℕ) : agmonTruncation k r = r / (1 + r * ((k : ℝ) + 1)⁻¹) := by
    unfold agmonTruncation
    have hc : 0 < (k : ℝ) + 1 := by positivity
    have hd : 0 < 1 + r * ((k : ℝ) + 1)⁻¹ := by positivity
    field_simp [hc.ne', hd.ne', (agmonTruncation_denom_pos k hr).ne']
  simpa only [heq] using hlim

variable {n : ℕ}

/-- Truncated exponential weight with an exterior cutoff. -/
def agmonWeight (ρ : Positions n → ℝ) {T : ℝ} (hT : 0 < T) (a : ℝ) (k : ℕ)
    (x : Positions n) : ℝ :=
  agmonCutoff hT (ρ x) * Real.exp (a * agmonTruncation k (ρ x))

theorem agmonWeight_smooth {ρ : Positions n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) {T : ℝ} (hT : 0 < T) (a : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (agmonWeight ρ hT a k) := by
  have hcap : ContDiff ℝ ∞ (fun x => agmonTruncation k (ρ x)) :=
    (contDiff_const.mul hρ).div (contDiff_const.add hρ)
      (fun x => (agmonTruncation_denom_pos k (hρ0 x)).ne')
  exact ((agmonCutoff_smooth hT).comp hρ).mul (Real.contDiff_exp.comp (contDiff_const.mul hcap))

theorem agmonWeight_perm {ρ : Positions n → ℝ}
    (hρ : ∀ (p : Equiv.Perm (Fin n)) (x : Positions n), ρ (x ∘ p) = ρ x)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (k : ℕ) (p : Equiv.Perm (Fin n)) (x : Positions n) :
    agmonWeight ρ hT a k (x ∘ p) = agmonWeight ρ hT a k x := by
  simp only [agmonWeight, hρ p x]

theorem agmonWeight_eq_zero {ρ : Positions n → ℝ} {T : ℝ} (hT : 0 < T)
    (a : ℝ) (k : ℕ) (x : Positions n) (hx : 0 ≤ ρ x) (h : ρ x ≤ T) :
    agmonWeight ρ hT a k x = 0 := by
  rw [agmonWeight, agmonCutoff_eq_zero hT hx h, zero_mul]

theorem agmonWeight_tendsto {ρ : Positions n → ℝ} {T : ℝ} (hT : 0 < T)
    (a : ℝ) (x : Positions n) (hx : 0 ≤ ρ x) :
    Tendsto (fun k => agmonWeight ρ hT a k x) atTop (𝓝 (agmonCutoff hT (ρ x) * Real.exp (a * ρ x))) := by
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_const_nhds.mul (agmonTruncation_tendsto hx)))

theorem agmonWeight_nonneg {ρ : Positions n → ℝ} {T : ℝ} (hT : 0 < T) (a : ℝ)
    (k : ℕ) (x : Positions n) : 0 ≤ agmonWeight ρ hT a k x :=
  mul_nonneg (agmonCutoff_mem_Icc hT (ρ x)).1 (Real.exp_nonneg _)

theorem agmonWeight_le_exp_radius {ρ : Positions n → ℝ} {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (k : ℕ) (x : Positions n) (hx : 0 ≤ ρ x) :
    agmonWeight ρ hT a k x ≤ Real.exp (a * ((k : ℝ) + 1)) := by
  calc
    _ ≤ 1 * Real.exp (a * agmonTruncation k (ρ x)) :=
      mul_le_mul_of_nonneg_right (agmonCutoff_mem_Icc hT (ρ x)).2 (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [one_mul, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (agmonTruncation_le_radius k hx) ha

private theorem fderiv_agmonWeight_apply {ρ : Positions n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {T : ℝ} (hT : 0 < T) (a : ℝ) (k : ℕ) (x v : Positions n) (hx : 0 ≤ ρ x) :
    fderiv ℝ (agmonWeight ρ hT a k) x v =
      (deriv (agmonCutoff hT) (ρ x) * Real.exp (a * agmonTruncation k (ρ x)) +
        a * (((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1 + ρ x) ^ 2) * agmonWeight ρ hT a k x) *
        fderiv ℝ ρ x v := by
  have hχ := ((agmonCutoff_smooth hT).differentiable (by simp) (ρ x)).hasDerivAt
  have he := ((hasDerivAt_agmonTruncation k hx).const_mul a).exp
  have h := (hχ.mul he).comp_hasFDerivAt x ((hρ.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ ((agmonCutoff hT * (fun r => Real.exp (a * agmonTruncation k r))) ∘ ρ) x v = _
  rw [h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [agmonWeight]
  ring

private theorem abs_fderiv_agmonWeight_le {ρ : Positions n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ r, |deriv (agmonCutoff hT) r| ≤ D)
    (k : ℕ) (x v : Positions n) (hx : 0 ≤ ρ x) (hv : |fderiv ℝ ρ x v| ≤ 1) :
    |fderiv ℝ (agmonWeight ρ hT a k) x v| ≤
      D * Real.exp (a * (T + 1)) + a * agmonWeight ρ hT a k x := by
  let s := ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1 + ρ x) ^ 2
  let p := deriv (agmonCutoff hT) (ρ x) * Real.exp (a * agmonTruncation k (ρ x))
  let q := a * s * agmonWeight ρ hT a k x
  have hp : |p| ≤ D * Real.exp (a * (T + 1)) := by
    by_cases hr : ρ x ≤ T + 1
    · dsimp only [p]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul (hD _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((agmonTruncation_le k hx).trans hr) ha)) (Real.exp_nonneg _) hD0
    · dsimp only [p]
      rw [deriv_agmonCutoff_eq_zero_of_outer hT (lt_of_not_ge hr), zero_mul, abs_zero]
      exact mul_nonneg hD0 (Real.exp_nonneg _)
  have hq : |q| ≤ a * agmonWeight ρ hT a k x := by
    have hs : s ∈ Icc 0 1 := agmonTruncation_derivative_mem_Icc k hx
    have hf := agmonWeight_nonneg hT a k x (ρ := ρ)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha hs.1) hf)]
    have hm : a * s ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 ha
    exact mul_le_mul_of_nonneg_right hm hf
  rw [fderiv_agmonWeight_apply hρ hT a k x v hx, abs_mul]
  have hmul : |p + q| * |fderiv ℝ ρ x v| ≤ |p + q| :=
    mul_le_of_le_one_right (abs_nonneg _) hv
  exact hmul.trans ((abs_add_le p q).trans (add_le_add hp hq))

/-- Each truncated weight and all of its coordinate derivatives are bounded. -/
theorem agmonWeight_bounded {ρ : Positions n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρD : ∀ x i j, |fderiv ℝ ρ x (coordinateDirection i j)| ≤ 1)
    {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (k : ℕ) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ (∀ x, |agmonWeight ρ hT a k x| ≤ B) ∧
      ∀ x i j, |fderiv ℝ (agmonWeight ρ hT a k) x (coordinateDirection i j)| ≤ D := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_agmonCutoff_bound hT
  let B := Real.exp (a * ((k : ℝ) + 1))
  have hB : 0 ≤ B := Real.exp_nonneg _
  refine ⟨B, D * Real.exp (a * (T + 1)) + a * B, hB, by positivity, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (agmonWeight_nonneg hT a k x)]
    exact agmonWeight_le_exp_radius hT ha k x (hρ0 x)
  · intro x i j
    exact (abs_fderiv_agmonWeight_le hρ hT ha hD0 hD k x _ (hρ0 x) (hρD x i j)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (agmonWeight_le_exp_radius hT ha k x (hρ0 x)) ha) _)

/-- The gradient envelope has one constant uniform in both the smooth
distance proxy and the truncation radii. -/
theorem agmonWeight_gradient_sq_le_uniform {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : Positions n → ℝ), ContDiff ℝ ∞ ρ →
      (∀ x, 0 ≤ ρ x) → (∀ x i j, |fderiv ℝ ρ x (coordinateDirection i j)| ≤ 1) →
      ∀ (k : ℕ) (x : Positions n),
      (∑ i : Fin n, ∑ j : Fin 3,
        (fderiv ℝ (agmonWeight ρ hT a k) x (coordinateDirection i j)) ^ 2) ≤
          C + (6 * (n : ℝ)) * a ^ 2 * (agmonWeight ρ hT a k x) ^ 2 := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_agmonCutoff_bound hT
  let K := D * Real.exp (a * (T + 1))
  have hK : 0 ≤ K := mul_nonneg hD0 (Real.exp_nonneg _)
  refine ⟨(6 * (n : ℝ)) * K ^ 2, by positivity, fun ρ hρ hρ0 hρD k x => ?_⟩
  let F := agmonWeight ρ hT a k x
  have hF : 0 ≤ F := agmonWeight_nonneg hT a k x
  have hEach (i : Fin n) (j : Fin 3) :
      (fderiv ℝ (agmonWeight ρ hT a k) x (coordinateDirection i j)) ^ 2 ≤
        2 * K ^ 2 + 2 * a ^ 2 * F ^ 2 := by
    have h := abs_fderiv_agmonWeight_le hρ hT ha hD0 hD k x _ (hρ0 x) (hρD x i j)
    have hs := (sq_le_sq₀ (abs_nonneg _) (add_nonneg hK (mul_nonneg ha hF))).mpr h
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (K - a * F)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin 3, (2 * K ^ 2 + 2 * a ^ 2 * F ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hEach i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      dsimp only [F]
      ring

end Isomerization
