import Isomerization.AmbientCutoffCommutator
import Isomerization.BallPartition

open Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def unitProductBallCutoff (x : Positions n) : ℝ :=
  ∏ i : Fin n, ballPartition 1 0 false (x i)

private theorem unitProductBallCutoff_contDiff : ContDiff ℝ ∞ (unitProductBallCutoff (n := n)) :=
  contDiff_prod fun i _ => (ballPartition_smooth 1 0 false).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) i).contDiff

private theorem unitProductBallCutoff_nonneg (x : Positions n) :
    0 ≤ unitProductBallCutoff x :=
  Finset.prod_nonneg fun i _ => ballPartition_nonneg 1 0 false (x i)

private theorem unitProductBallCutoff_le_one (x : Positions n) :
    unitProductBallCutoff x ≤ 1 := by
  apply Finset.prod_le_one
  · exact fun i _ => ballPartition_nonneg 1 0 false (x i)
  · intro i _
    have h := ballPartition_square_sum 1 0 (x i)
    rw [Fintype.sum_bool] at h
    nlinarith [sq_nonneg (ballPartition 1 0 true (x i))]

private theorem unitProductBallCutoff_one (x : Positions n) (hx : ∀ i, ‖x i‖ ≤ 1) :
    unitProductBallCutoff x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact (ballPartition_on_inner zero_lt_one (by simpa using hx i)).1

private theorem unitProductBallCutoff_nonzero (x : Positions n) (hx : unitProductBallCutoff x ≠ 0)
    (i : Fin n) : ‖x i‖ < 2 := by
  by_contra! hi
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i)
    (ballPartition_on_outer zero_lt_one (by simpa using hi)).1)

private theorem unitProductBallCutoff_compact : HasCompactSupport (unitProductBallCutoff (n := n)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) ?_
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
    fun i => (unitProductBallCutoff_nonzero x hx i).le)

private theorem unitProductBallCutoff_perm (p : Equiv.Perm (Fin n)) (x : Positions n) :
    unitProductBallCutoff (x ∘ p) = unitProductBallCutoff x := by
  apply Fintype.prod_equiv p
  exact fun _ => rfl

/-- Smooth cutoff equal to one on the product of radius (R/16) closed
balls, and vanishing outside the product of radius (R/8) open balls. -/
def scaledProductBallCutoff (c : Positions n) (R : ℝ) (x : Positions n) : ℝ :=
  unitProductBallCutoff ((R / 16)⁻¹ • (x - c))

theorem scaledProductBallCutoff_contDiff (c : Positions n) (R : ℝ) :
    ContDiff ℝ ∞ (scaledProductBallCutoff c R) :=
  unitProductBallCutoff_contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem scaledProductBallCutoff_norm_le_one (c : Positions n) (R : ℝ) (x : Positions n) :
    ‖scaledProductBallCutoff c R x‖ ≤ 1 := by
  change ‖unitProductBallCutoff ((R / 16)⁻¹ • (x - c))‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (unitProductBallCutoff_nonneg _)]
  exact unitProductBallCutoff_le_one _

private theorem norm_scaledProductCoordinate (c x : Positions n) {R : ℝ} (hR : 0 < R) (i : Fin n) :
    ‖((R / 16)⁻¹ • (x - c)) i‖ = dist (x i) (c i) / (R / 16) := by
  have h : 0 < R / 16 := by positivity
  change ‖(R / 16)⁻¹ • (x i - c i)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le), ← dist_eq_norm_sub, inv_mul_eq_div]

theorem scaledProductBallCutoff_one (c x : Positions n) {R : ℝ} (hR : 0 < R)
    (hx : ∀ i, dist (x i) (c i) ≤ R / 16) :
    scaledProductBallCutoff c R x = 1 := by
  apply unitProductBallCutoff_one
  intro i
  rw [norm_scaledProductCoordinate c x hR i]
  exact (div_le_one (by positivity)).mpr (hx i)

theorem scaledProductBallCutoff_nonzero (c x : Positions n) {R : ℝ} (hR : 0 < R)
    (hx : scaledProductBallCutoff c R x ≠ 0) (i : Fin n) : dist (x i) (c i) < R / 8 := by
  have h := unitProductBallCutoff_nonzero _ hx i
  rw [norm_scaledProductCoordinate c x hR i, div_lt_iff₀ (by positivity : 0 < R / 16)] at h
  linarith only [h]

theorem scaledProductBallCutoff_compact (c : Positions n) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (scaledProductBallCutoff c R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (R / 8)) ?_
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R / 8)).mpr
  intro i
  exact (dist_eq_norm (x i) (c i)) ▸ (scaledProductBallCutoff_nonzero c x hR hx i).le

theorem scaledProductBallCutoff_perm (c : Positions n) (R : ℝ) (p : Equiv.Perm (Fin n))
    (hc : ∀ i, c (p i) = c i) (x : Positions n) :
    scaledProductBallCutoff c R (x ∘ p) = scaledProductBallCutoff c R x := by
  have h : (R / 16)⁻¹ • (x ∘ p - c) = ((R / 16)⁻¹ • (x - c)) ∘ p := by
    funext i
    change (R / 16)⁻¹ • (x (p i) - c i) = (R / 16)⁻¹ • (x (p i) - c (p i))
    rw [hc]
  simpa only [scaledProductBallCutoff, h] using unitProductBallCutoff_perm p ((R / 16)⁻¹ • (x - c))

theorem scaledProductBallCutoff_blockPerm (S : Finset (Fin n)) (a b : Spatial)
    (R : ℝ) (p : Equiv.Perm (Fin n)) (hp : ∀ i, p i ∈ S ↔ i ∈ S) (x : Positions n) :
    scaledProductBallCutoff (fun i => if i ∈ S then a else b) R (x ∘ p) =
      scaledProductBallCutoff (fun i => if i ∈ S then a else b) R x := by
  apply scaledProductBallCutoff_perm
  exact fun i => by simp [hp i]

private theorem fderiv_affine_scale (g : Positions n → ℝ) (hg : Differentiable ℝ g)
    (a : ℝ) (c x v : Positions n) :
    fderiv ℝ (fun y => g (a • (y - c))) x v =
      a * fderiv ℝ g (a • (x - c)) v := by
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul a
  have h := ((hg _).hasFDerivAt.comp x h₁).fderiv
  change fderiv ℝ (fun y => g (a • (y - c))) x =
    (fderiv ℝ g (a • (x - c))).comp (a • ContinuousLinearMap.id ℝ (Positions n)) at h
  rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private theorem scaledProductBallCutoff_slope (c : Positions n) (R : ℝ) (i : Fin n) (j : Fin 3) :
    cutoffSlope (scaledProductBallCutoff c R) i j =
      fun x => (R / 16)⁻¹ * cutoffSlope unitProductBallCutoff i j ((R / 16)⁻¹ • (x - c)) := by
  funext x
  exact fderiv_affine_scale unitProductBallCutoff (unitProductBallCutoff_contDiff.differentiable (by simp))
    (R / 16)⁻¹ c x (coordinateDirection i j)

private theorem scaledProductBallCutoff_curvature (c : Positions n) (R : ℝ)
    (i : Fin n) (j : Fin 3) (x : Positions n) :
    cutoffCurvature (scaledProductBallCutoff c R) i j x =
      ((R / 16)⁻¹) ^ 2 * cutoffCurvature unitProductBallCutoff i j ((R / 16)⁻¹ • (x - c)) := by
  unfold cutoffCurvature
  rw [scaledProductBallCutoff_slope]
  let a := (R / 16)⁻¹
  let g := cutoffSlope (unitProductBallCutoff (n := n)) i j
  have hg := (cutoffSlope_contDiff unitProductBallCutoff_contDiff i j).differentiable (by simp)
  let k (y : Positions n) := g (a • (y - c))
  have hk : Differentiable ℝ k := hg.comp ((differentiable_id.sub_const c).const_smul a)
  change fderiv ℝ (a • k) x (coordinateDirection i j) =
    a ^ 2 * fderiv ℝ g (a • (x - c)) (coordinateDirection i j)
  rw [fderiv_const_smul (hk x), ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [show fderiv ℝ k x (coordinateDirection i j) =
    a * fderiv ℝ g (a • (x - c)) (coordinateDirection i j) from
      fderiv_affine_scale g hg a c x (coordinateDirection i j)]
  ring

private theorem unitProductBallCutoff_derivative_bounds (n : ℕ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (∀ x i j, ‖cutoffSlope (unitProductBallCutoff (n := n)) i j x‖ ≤ K) ∧
      (∀ x i j, ‖cutoffCurvature (unitProductBallCutoff (n := n)) i j x‖ ≤ L) := by
  have h₁ (p : Fin n × Fin 3) :
      ∃ C : ℝ, ∀ x, ‖cutoffSlope unitProductBallCutoff p.1 p.2 x‖ ≤ C := by
    have hc := (unitProductBallCutoff_compact (n := n)).fderiv_apply ℝ (coordinateDirection p.1 p.2)
    exact hc.exists_bound_of_continuous (cutoffSlope_contDiff unitProductBallCutoff_contDiff p.1 p.2).continuous
  have h₂ (p : Fin n × Fin 3) :
      ∃ C : ℝ, ∀ x, ‖cutoffCurvature unitProductBallCutoff p.1 p.2 x‖ ≤ C := by
    have hc := (unitProductBallCutoff_compact (n := n)).fderiv_apply ℝ (coordinateDirection p.1 p.2)
    exact (hc.fderiv_apply ℝ (coordinateDirection p.1 p.2)).exists_bound_of_continuous
      (cutoffCurvature_continuous unitProductBallCutoff_contDiff p.1 p.2)
  choose K hK using h₁
  choose L hL using h₂
  refine ⟨∑ p, ‖K p‖, ∑ p, ‖L p‖, by positivity, by positivity, ?_, ?_⟩
  · intro x i j
    exact (hK (i, j) x).trans ((le_abs_self (K (i, j))).trans
      (Finset.single_le_sum (fun p _ => norm_nonneg (K p)) (Finset.mem_univ (i, j))))
  · intro x i j
    exact (hL (i, j) x).trans ((le_abs_self (L (i, j))).trans
      (Finset.single_le_sum (fun p _ => norm_nonneg (L p)) (Finset.mem_univ (i, j))))

/-- Coordinate derivative constants depend only on the number of coordinates,
and are independent of the radius and the two block centers. -/
theorem scaledProductBallCutoff_derivative_bounds (n : ℕ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ (c : Positions n) {R : ℝ}, 0 < R →
      (∀ x i j, ‖cutoffSlope (scaledProductBallCutoff c R) i j x‖ ≤ K / R) ∧
      (∀ x i j, ‖cutoffCurvature (scaledProductBallCutoff c R) i j x‖ ≤ C / R ^ 2) := by
  obtain ⟨K, C, hK, hC, h₁, h₂⟩ := unitProductBallCutoff_derivative_bounds n
  refine ⟨16 * K, 16 ^ 2 * C, by positivity, by positivity, ?_⟩
  intro c R hR
  have ha : 0 ≤ (R / 16)⁻¹ := by positivity
  constructor
  · intro x i j
    rw [scaledProductBallCutoff_slope, norm_mul, Real.norm_eq_abs, abs_of_nonneg ha]
    calc
      _ ≤ (R / 16)⁻¹ * K := mul_le_mul_of_nonneg_left (h₁ _ i j) ha
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · intro x i j
    rw [scaledProductBallCutoff_curvature, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ((R / 16)⁻¹) ^ 2 * C := mul_le_mul_of_nonneg_left (h₂ _ i j) (sq_nonneg _)
      _ = _ := by simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring

end Isomerization
