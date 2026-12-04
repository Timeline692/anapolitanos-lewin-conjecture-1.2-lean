import Isomerization.BallPartition

open Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The inside cutoffs of a finite collection of balls and their common
exterior cutoff on the exterior label. -/
def multiBallPartition (R : ℝ) (c : ι → Spatial) : Option ι → Spatial → ℝ
  | none => fun x => ∏ a, ballPartition R (c a) true x
  | some a => ballPartition R (c a) false

theorem multiBallPartition_smooth (R : ℝ) (c : ι → Spatial) (b : Option ι) :
    ContDiff ℝ ∞ (multiBallPartition R c b) := by
  cases b
  · exact contDiff_prod fun a _ => ballPartition_smooth R (c a) true
  · exact ballPartition_smooth R _ false

theorem multiBallPartition_nonneg (R : ℝ) (c : ι → Spatial) (b : Option ι) (x : Spatial) :
    0 ≤ multiBallPartition R c b x := by
  cases b with
  | none => exact Finset.prod_nonneg fun a _ => ballPartition_nonneg R (c a) true x
  | some a => exact ballPartition_nonneg R (c a) false x

theorem multiBallPartition_inside_support {R : ℝ} (hR : 0 < R) (c : ι → Spatial) (a : ι) :
    Function.support (multiBallPartition R c (some a)) ⊆ ball (c a) (2 * R) :=
  ballPartition_inside_support hR (c a)

theorem multiBallPartition_inside_compact {R : ℝ} (hR : 0 < R) (c : ι → Spatial) (a : ι) :
    HasCompactSupport (multiBallPartition R c (some a)) :=
  ballPartition_inside_compact hR (c a)

omit [Fintype ι] in
private theorem multiBall_inside_exclusive {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) {a b : ι} (hab : a ≠ b)
    {x : Spatial} (ha : ballPartition R (c a) false x ≠ 0) :
    ballPartition R (c b) false x = 0 := by
  by_contra hb
  have h₁ := mem_ball.mp ((ballPartition_inside_support hR (c a)) ha)
  have h₂ := mem_ball.mp ((ballPartition_inside_support hR (c b)) hb)
  have hd := dist_triangle (c a) x (c b)
  rw [dist_comm (c a) x] at hd
  linarith only [hsep hab, hd, h₁, h₂]

theorem multiBallPartition_exterior_zero {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    {a : ι} {x : Spatial} (hx : dist x (c a) ≤ R) : multiBallPartition R c none x = 0 := by
  change (∏ b, ballPartition R (c b) true x) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ a) (ballPartition_on_inner hR hx).2

theorem multiBallPartition_exterior_support {R : ℝ} (hR : 0 < R) (c : ι → Spatial) :
    Function.support (multiBallPartition R c none) ⊆ {x | ∀ a, R < dist x (c a)} := by
  intro x hx a
  by_contra! h
  exact hx (multiBallPartition_exterior_zero hR h)

theorem multiBallPartition_on_inner {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) {a : ι} {x : Spatial}
    (hx : dist x (c a) ≤ R) :
    multiBallPartition R c (some a) x = 1 ∧
      ∀ b ≠ some a, multiBallPartition R c b x = 0 := by
  have hin := (ballPartition_on_inner hR hx).1
  refine ⟨hin, fun b hb => ?_⟩
  cases b with
  | none => exact multiBallPartition_exterior_zero hR hx
  | some b =>
    have hab : a ≠ b := fun h => hb (congrArg Option.some h.symm)
    exact multiBall_inside_exclusive hR hsep hab (hin.trans_ne one_ne_zero)

/-- If the outer balls have disjoint interiors, the cutoffs have exactly
unit sum of squares at every point. -/
theorem multiBallPartition_square_sum {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (x : Spatial) :
    ∑ b : Option ι, multiBallPartition R c b x ^ 2 = 1 := by
  classical
  let A (a : ι) := ballPartition R (c a) false x
  let B (a : ι) := ballPartition R (c a) true x
  have hid (a : ι) : B a ^ 2 + A a ^ 2 = 1 := by
    simpa only [Fintype.sum_bool] using ballPartition_square_sum R (c a) x
  rw [Fintype.sum_option]
  change (∏ a, B a) ^ 2 + (∑ a, A a ^ 2) = 1
  rw [← Finset.prod_pow]
  by_cases hA : ∃ a, A a ≠ 0
  · obtain ⟨a, ha⟩ := hA
    have hzero (b : ι) (hb : b ≠ a) : A b = 0 :=
      multiBall_inside_exclusive hR hsep hb.symm ha
    have hBsquare (b : ι) (hb : b ≠ a) : B b ^ 2 = 1 := by
      simpa only [hzero b hb, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hid b
    have hsum : (∑ b, A b ^ 2) = A a ^ 2 := by
      refine Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_
      intro b _ hb
      rw [hzero b hb, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hprod : (∏ b, B b ^ 2) = B a ^ 2 := by
      refine Finset.prod_eq_single_of_mem a (Finset.mem_univ a) ?_
      intro b _ hb
      exact hBsquare b hb
    rw [hsum, hprod, hid]
  · push_neg at hA
    have hsum : (∑ a, A a ^ 2) = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [hA a, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    have hprod : (∏ a, B a ^ 2) = 1 := by
      refine Finset.prod_eq_one fun a _ => ?_
      simpa only [hA a, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using hid a
    rw [hsum, hprod, add_zero]

private theorem ballPartition_le_one (R : ℝ) (c : Spatial) (b : Bool) (x : Spatial) :
    ballPartition R c b x ≤ 1 := by
  have h : ballPartition R c b x ^ 2 ≤ ∑ i : Bool, ballPartition R c i x ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (ballPartition R c i x)) (Finset.mem_univ b)
  rw [ballPartition_square_sum] at h
  exact (sq_le_sq₀ (ballPartition_nonneg R c b x) zero_le_one).mp (by simpa only [one_pow] using h)

private theorem multiBallExterior_derivative [DecidableEq ι] (R : ℝ) (c : ι → Spatial)
    (x v : Spatial) :
    fderiv ℝ (multiBallPartition R c none) x v =
      ∑ a, (∏ b ∈ Finset.univ.erase a, ballPartition R (c b) true x) *
        fderiv ℝ (ballPartition R (c a) true) x v := by
  change fderiv ℝ (fun y => ∏ a, ballPartition R (c a) true y) x v = _
  rw [fderiv_finset_prod (u := Finset.univ) (fun a _ =>
    (ballPartition_smooth R (c a) true).differentiable (by simp) x)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- For finitely many centers the squared directional cutoff derivatives
are uniformly bounded by a constant times the inverse square of the radius. -/
theorem multiBallPartition_directional_square_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (c : ι → Spatial) (x v : Spatial),
      (∑ b : Option ι, (fderiv ℝ (multiBallPartition R c b) x v) ^ 2) ≤
        C / R ^ 2 * ‖v‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hball⟩ := ballPartition_directional_square_sum_le
  let N : ℝ := Fintype.card ι
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(N ^ 2 + N) * C, by positivity, fun {R} hR c x v => ?_⟩
  let S := C / R ^ 2 * ‖v‖ ^ 2
  let T := Real.sqrt S
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hT' : T ^ 2 = S := Real.sq_sqrt hS
  have hsq (a : ι) (b : Bool) :
      (fderiv ℝ (ballPartition R (c a) b) x v) ^ 2 ≤ S := by
    have hs : (fderiv ℝ (ballPartition R (c a) b) x v) ^ 2 ≤
        ∑ i : Bool, (fderiv ℝ (ballPartition R (c a) i) x v) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (fderiv ℝ (ballPartition R (c a) i) x v))
        (Finset.mem_univ b)
    exact hs.trans (hball hR (c a) x v)
  have habs (a : ι) : |fderiv ℝ (ballPartition R (c a) true) x v| ≤ T := by
    apply (sq_le_sq₀ (abs_nonneg _) hT).mp
    rw [sq_abs, hT']
    exact hsq a true
  let L (a : ι) := ∏ b ∈ Finset.univ.erase a, ballPartition R (c b) true x
  let D (a : ι) := fderiv ℝ (ballPartition R (c a) true) x v
  have hL₀ (a : ι) : 0 ≤ L a :=
    Finset.prod_nonneg fun b _ => ballPartition_nonneg R (c b) true x
  have hL₁ (a : ι) : L a ≤ 1 :=
    Finset.prod_le_one (fun b _ => ballPartition_nonneg R (c b) true x)
      (fun b _ => ballPartition_le_one R (c b) true x)
  have hext : |fderiv ℝ (multiBallPartition R c none) x v| ≤ N * T := by
    rw [multiBallExterior_derivative]
    change |∑ a, L a * D a| ≤ _
    calc
      _ ≤ ∑ a, |L a * D a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : ι, T := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (hL₀ a)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hL₁ a)).trans (habs a)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  have hextsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hN hT)).2 hext
  rw [sq_abs, mul_pow, hT'] at hextsq
  have hinsq : (∑ a, (fderiv ℝ (multiBallPartition R c (some a)) x v) ^ 2) ≤ N * S := by
    calc
      _ ≤ ∑ _a : ι, S := Finset.sum_le_sum fun a _ => hsq a false
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
  rw [Fintype.sum_option]
  calc
    _ ≤ N ^ 2 * S + N * S := add_le_add hextsq hinsq
    _ = _ := by dsimp only [S]; ring

/-- The uniform inverse-square bound summed over the three Cartesian directions. -/
theorem multiBallPartition_gradient_square_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (c : ι → Spatial) (x : Spatial),
      (∑ j : Fin 3, ∑ b : Option ι,
        (fderiv ℝ (multiBallPartition R c b) x (EuclideanSpace.single j 1)) ^ 2) ≤
        C / R ^ 2 := by
  obtain ⟨C, hC, h⟩ := multiBallPartition_directional_square_sum_le (ι := ι)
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
