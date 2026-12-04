import Isomerization.ComplexNullCone
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open Set MvPolynomial

noncomputable section
namespace Isomerization

/-- Two analytic factors that are individually nonzero on the complex null cone
are simultaneously nonzero at a point of the cone. -/
theorem exists_complexNullCone_mul_ne_zero {f g : (Fin 3 → ℂ) → ℂ}
    (hf : Continuous f) (hg : AnalyticOnNhd ℂ g univ)
    (hf₀ : ∃ z ∈ complexNullCone, f z ≠ 0) (hg₀ : ∃ z ∈ complexNullCone, g z ≠ 0) :
    ∃ z ∈ complexNullCone, f z * g z ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hf₀
  obtain ⟨y, hy, hgy⟩ := hg₀
  by_contra! h
  apply hgy
  refine eq_zero_on_complexNullCone_of_nonzero_test hf hg hx hfx ?_ y hy
  intro z hz hfz
  exact (mul_eq_zero.mp (h z hz)).resolve_left hfz

private theorem analyticOnNhd_complex_polynomial_eval (p : MvPolynomial (Fin 3) ℂ) :
    AnalyticOnNhd ℂ (fun z => p.eval z) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticOnNhd_const (v := a) (s := (univ : Set (Fin 3 → ℂ))))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => z i) univ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticOnNhd univ
    simpa only [map_mul, eval_X] using hp.mul hi

/-- The product of polynomial factors that each have a nonzero null-cone
evaluation has a nonzero null-cone evaluation. -/
theorem exists_complexNullCone_eval_mul_ne_zero {p q : MvPolynomial (Fin 3) ℂ}
    (hp : ∃ z ∈ complexNullCone, p.eval z ≠ 0)
    (hq : ∃ z ∈ complexNullCone, q.eval z ≠ 0) :
    ∃ z ∈ complexNullCone, (p * q).eval z ≠ 0 := by
  simpa only [map_mul] using exists_complexNullCone_mul_ne_zero
    (continuousOn_univ.mp (analyticOnNhd_complex_polynomial_eval p).continuousOn)
    (analyticOnNhd_complex_polynomial_eval q) hp hq

/-- A real homogeneous polynomial with nonzero complexification on the null
cone has a nonzero evaluation on the real unit sphere. -/
theorem exists_real_unit_eval_ne_zero_of_complexNullCone {p : MvPolynomial (Fin 3) ℝ}
    {n : ℕ} (hp : p.IsHomogeneous n)
    (hCone : ∃ z ∈ complexNullCone, (p.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ u : Fin 3 → ℝ, ∑ i, u i ^ 2 = 1 ∧ p.eval u ≠ 0 := by
  have hScale (t : ℝ) (x : Fin 3 → ℝ) : p.eval (fun i => t * x i) = t ^ n * p.eval x := by
    simp only [eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hDeg : ∑ i, a i = n := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ha)
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDeg]
    ring
  have hp0 : p ≠ 0 := by
    obtain ⟨z, _, hz⟩ := hCone
    intro h
    exact hz (by simp [h])
  by_contra! h
  apply hp0
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_cases hx : x = 0
  · subst x
    if hn : n = 0 then
      let u : Fin 3 → ℝ := Fin.cons 1 (fun _ : Fin 2 => 0)
      have hunit : ∑ i : Fin 3, u i ^ 2 = 1 := by
        simp [u, Fin.sum_univ_succ]
      simpa [hn, h _ hunit] using hScale 0 u
    else
      simpa [zero_pow hn] using hScale 0 (0 : Fin 3 → ℝ)
  · have hPos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! hzero
        exact hx (funext hzero)
      exact (sq_pos_of_ne_zero hi).trans_le
        (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
    let r := Real.sqrt (∑ i, x i ^ 2)
    have hr : r ≠ 0 := (Real.sqrt_pos.2 hPos).ne'
    have hr2 : r ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hPos.le
    have hunit : ∑ i, (r⁻¹ * x i) ^ 2 = 1 := by
      simp only [mul_pow, ← Finset.mul_sum, ← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr)]
    exact (mul_eq_zero.mp ((hScale r⁻¹ x).symm.trans (h _ hunit))).resolve_left
      (pow_ne_zero n (inv_ne_zero hr))

/-- The quadratic polynomial defining the complex null cone. -/
def complexNullConeQuadratic : MvPolynomial (Fin 3) ℂ := ∑ i, X i ^ 2

private theorem eval_complexNullConeQuadratic (z : Fin 3 → ℂ) :
    complexNullConeQuadratic.eval z = ∑ i, z i ^ 2 := by
  simp [complexNullConeQuadratic]

private theorem finSuccEquiv_complexNullConeQuadratic :
    finSuccEquiv ℂ 2 complexNullConeQuadratic =
      Polynomial.X ^ 2 + Polynomial.C (X 0 ^ 2 + X 1 ^ 2) := by
  rw [complexNullConeQuadratic, Fin.sum_univ_three]
  change finSuccEquiv ℂ 2 (X 0 ^ 2 + X (Fin.succ (0 : Fin 2)) ^ 2 +
    X (Fin.succ (1 : Fin 2)) ^ 2) = _
  simp only [map_add, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  ac_rfl

/-- A polynomial vanishing on the complex null cone is divisible by its
quadratic equation. The monic division remainder is affine in the first
coordinate, and its coefficients are detected using the two square roots. -/
theorem complexNullConeQuadratic_dvd_of_eval_eq_zero {p : MvPolynomial (Fin 3) ℂ}
    (hp : ∀ z ∈ complexNullCone, p.eval z = 0) : complexNullConeQuadratic ∣ p := by
  let e := finSuccEquiv ℂ 2
  let d : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
  let Q : Polynomial (MvPolynomial (Fin 2) ℂ) := Polynomial.X ^ 2 + Polynomial.C d
  have hQ : e complexNullConeQuadratic = Q := finSuccEquiv_complexNullConeQuadratic
  have hQdegree : Q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hQmonic : Q.Monic := Polynomial.monic_X_pow_add_C d (by decide)
  have hQ1 : Q ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hQdegree
    omega
  let v := e p %ₘ Q
  have hvDeg : v.natDegree < 2 := by
    simpa only [hQdegree] using (e p).natDegree_modByMonic_lt hQmonic hQ1
  let A := v.coeff 0
  let B := v.coeff 1
  have hvEval (x : Fin 2 → ℂ) (t : ℂ) : v.eval₂ (eval x) t = A.eval x + t * B.eval x := by
    rw [Polynomial.eval₂_eq_sum_range' _ hvDeg]
    simp [Finset.sum_range_succ, A, B, mul_comm]
  have hvRoot (x : Fin 2 → ℂ) (t : ℂ) (ht : t ^ 2 = - d.eval x) :
      A.eval x + t * B.eval x = 0 := by
    have hzEval : p.eval (Fin.cons t x) = 0 := by
      apply hp
      change ∑ i : Fin 3, (Fin.cons t x : Fin 3 → ℂ) i ^ (2 : ℕ) = 0
      have h := add_neg_cancel (d.eval x)
      rw [← ht] at h
      simpa [Fin.sum_univ_succ, Fin.sum_univ_one, d, add_comm] using h
    have hPeval : (e p).eval₂ (eval x) t = 0 := by
      rw [eval_eq_eval_mv_eval', Polynomial.eval_map] at hzEval
      exact hzEval
    have hQeval : Q.eval₂ (eval x) t = 0 := by simp [Q, ht]
    have hdecomp := congrArg (Polynomial.eval₂RingHom (eval x) t)
      (Polynomial.modByMonic_add_div (e p) hQmonic)
    rw [← hvEval]
    simpa only [v, Polynomial.coe_eval₂RingHom, map_add, map_mul, hQeval, zero_mul,
      add_zero, hPeval] using hdecomp
  have hA : A = 0 := by
    apply MvPolynomial.funext
    intro x
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-d.eval x) zero_lt_two
    have hPos := hvRoot x t ht
    have hNeg := hvRoot x (-t) (by simpa only [neg_sq] using ht)
    rw [map_zero]
    linear_combination (hPos + hNeg) / 2
  have hB : B = 0 := by
    have hDB : d * B = 0 := by
      apply MvPolynomial.funext
      intro x
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-d.eval x) zero_lt_two
      have hb := hvRoot x t ht
      rw [hA, map_zero, zero_add] at hb
      rw [map_mul, map_zero]
      linear_combination -t * hb + B.eval x * ht
    have hd : d ≠ 0 := by
      intro h
      have heval := congrArg (eval (Fin.cons 1 (fun _ : Fin 1 => 0) : Fin 2 → ℂ)) h
      change (eval (Fin.cons 1 (fun _ : Fin 1 => 0))) (X 0 ^ 2 +
        X (Fin.succ (0 : Fin 1)) ^ 2) = 0 at heval
      norm_num at heval
    exact (mul_eq_zero.mp hDB).resolve_left hd
  have hv0 : v = 0 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    rcases i with _ | _ | i
    · exact hA
    · exact hB
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨r, hr⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hQmonic).mp hv0
  refine ⟨e.symm r, e.injective ?_⟩
  simpa only [map_mul, AlgEquiv.apply_symm_apply, hQ] using hr

private theorem pderiv_complexNullConeQuadratic (i : Fin 3) :
    pderiv i complexNullConeQuadratic = 2 * (X i : MvPolynomial (Fin 3) ℂ) := by
  unfold complexNullConeQuadratic
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private theorem complexNullConeQuadratic_mul_pderiv_pow (i : Fin 3) (k : ℕ) :
    complexNullConeQuadratic * pderiv i (complexNullConeQuadratic ^ k) =
      (2 * (k : MvPolynomial (Fin 3) ℂ)) * complexNullConeQuadratic ^ k * X i := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pderiv_pow, pderiv_complexNullConeQuadratic, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

private theorem complexNullConeQuadratic_ne_zero : complexNullConeQuadratic ≠ 0 := by
  intro h
  have hDeg : (finSuccEquiv ℂ 2 complexNullConeQuadratic).natDegree = 2 := by
    rw [finSuccEquiv_complexNullConeQuadratic, Polynomial.natDegree_X_pow_add_C]
  simp [h] at hDeg

set_option maxHeartbeats 800000 in
private theorem next_complexNullConeQuadratic_pow_dvd {p : MvPolynomial (Fin 3) ℂ}
    {n k : ℕ} (hp : p.IsHomogeneous n) (hHarm : ∑ i, pderiv i (pderiv i p) = 0)
    (hDvd : complexNullConeQuadratic ^ (k + 1) ∣ p) :
    complexNullConeQuadratic ^ (k + 2) ∣ p := by
  let Q := complexNullConeQuadratic
  obtain ⟨R, hR⟩ := hDvd
  change p = Q ^ (k + 1) * R at hR
  let E := ∑ i : Fin 3, X i * pderiv i R
  let D := ∑ i : Fin 3, pderiv i (pderiv i R)
  let a : MvPolynomial (Fin 3) ℂ := 2 * ((k : MvPolynomial (Fin 3) ℂ) + 1)
  let V (i : Fin 3) := a * X i * R + Q * pderiv i R
  have hQ : Q ≠ 0 := complexNullConeQuadratic_ne_zero
  have hQderiv (i : Fin 3) : pderiv i Q = 2 * X i := pderiv_complexNullConeQuadratic i
  have hDeriv (i : Fin 3) : pderiv i p = Q ^ k * V i := by
    rw [hR, pderiv_mul, pderiv_pow, Nat.add_sub_cancel, hQderiv, pow_succ]
    push_cast
    dsimp only [V, a]
    ring
  have hXV : ∑ i : Fin 3, X i * V i = Q * (a * R + E) := by
    calc
      _ = ∑ i : Fin 3, (a * R * X i ^ 2 + Q * (X i * pderiv i R)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [V]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change a * R * Q + Q * E = Q * (a * R + E)
        ring
  have hEuler : E = ((n : MvPolynomial (Fin 3) ℂ) - a) * R := by
    have he' : Q ^ k * Q * (a * R + E) = Q ^ k * Q * (n * R) := by
      calc
        _ = Q ^ k * ∑ i : Fin 3, X i * V i := by rw [hXV, mul_assoc]
        _ = ∑ i : Fin 3, X i * pderiv i p := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hDeriv]
          ring
        _ = _ := by rw [hp.sum_X_mul_pderiv, nsmul_eq_mul, hR, pow_succ]; ring
    have := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hQ) hQ) he'
    linear_combination this
  have hAderiv (i : Fin 3) : pderiv i a = 0 := by
    have ha : a = C (2 * ((k : ℂ) + 1)) := by
      simp only [a, map_mul, map_add, map_natCast, map_one, map_ofNat]
    rw [ha, pderiv_C]
  have hVderiv (i : Fin 3) :
      pderiv i (V i) = a * R + (a + 2) * (X i * pderiv i R) + Q * pderiv i (pderiv i R) := by
    simp only [V, map_add, pderiv_mul, hAderiv, zero_mul, zero_add, pderiv_X_self,
      mul_one, hQderiv]
    ring
  have hSumVderiv : ∑ i : Fin 3, pderiv i (V i) = 3 * a * R + (a + 2) * E + Q * D := by
    simp_rw [hVderiv, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [E, D, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hSecond (i : Fin 3) : Q * pderiv i (pderiv i p) =
      Q ^ k * ((2 * (k : MvPolynomial (Fin 3) ℂ)) * (X i * V i) + Q * pderiv i (V i)) := by
    have hPower : Q * pderiv i (Q ^ k) = (2 * (k : MvPolynomial (Fin 3) ℂ)) * Q ^ k * X i :=
      complexNullConeQuadratic_mul_pderiv_pow i k
    rw [hDeriv, pderiv_mul, mul_add, ← mul_assoc Q (pderiv _ _), hPower]
    ring
  have hZero : Q ^ k * Q * ((2 * (k : MvPolynomial (Fin 3) ℂ)) * (a * R + E) +
      (3 * a * R + (a + 2) * E + Q * D)) = 0 := by
    calc
      _ = ∑ i, Q * pderiv i (pderiv i p) := by
        simp_rw [hSecond, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          hXV, hSumVderiv]
        ring
      _ = 0 := by rw [← Finset.mul_sum, hHarm, mul_zero]
  have hCombined : ((2 * (k : MvPolynomial (Fin 3) ℂ)) * (a * R + E) +
      (3 * a * R + (a + 2) * E + Q * D)) = 0 :=
    (mul_eq_zero.mp hZero).resolve_left (mul_ne_zero (pow_ne_zero k hQ) hQ)
  let c : ℂ := ((k : ℂ) + 1) * (4 * (n : ℂ) - 4 * k - 2)
  have hc : c ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (show k + 1 ≠ 0 by omega)
    · have hInt : (4 : ℤ) * n - 4 * k - 2 ≠ 0 := by omega
      exact_mod_cast hInt
  have hEq : C c * R + Q * D = 0 := by
    rw [hEuler] at hCombined
    dsimp only [c, a] at hCombined ⊢
    simp only [map_mul, map_sub, map_add, map_natCast, map_one, map_ofNat]
    linear_combination hCombined
  have hDiv : R = Q * (-(C c⁻¹) * D) := by
    have hMul : C c⁻¹ * C c = (1 : MvPolynomial (Fin 3) ℂ) := by
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    linear_combination C c⁻¹ * hEq - R * hMul
  refine ⟨-(C c⁻¹) * D, ?_⟩
  rw [hR, hDiv, pow_succ Q (k + 1), mul_assoc]

/-- A nonzero homogeneous harmonic polynomial has a nonzero evaluation on the
complex null cone. The harmonic equation excludes every nonzero multiple of
the cone equation by forcing divisibility by its arbitrarily high powers. -/
theorem exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic
    {p : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (hHarm : ∑ i, pderiv i (pderiv i p) = 0) (hp₀ : p ≠ 0) :
    ∃ z ∈ complexNullCone, p.eval z ≠ 0 := by
  by_contra! h
  have hPowers (k : ℕ) : complexNullConeQuadratic ^ (k + 1) ∣ p := by
    induction k with
    | zero => simpa using complexNullConeQuadratic_dvd_of_eval_eq_zero h
    | succ k hk => exact next_complexNullConeQuadratic_pow_dvd hp hHarm hk
  let e := finSuccEquiv ℂ 2
  let k := (e p).natDegree
  have hDvd := map_dvd e (hPowers k)
  have hDegree : (e complexNullConeQuadratic).natDegree = 2 := by
    change (finSuccEquiv ℂ 2 complexNullConeQuadratic).natDegree = 2
    rw [finSuccEquiv_complexNullConeQuadratic, Polynomial.natDegree_X_pow_add_C]
  have heP : e p ≠ 0 := by simpa using hp₀
  have hLe := Polynomial.natDegree_le_of_dvd hDvd heP
  rw [map_pow, Polynomial.natDegree_pow, hDegree] at hLe
  change (k + 1) * 2 ≤ k at hLe
  omega

/-- Two nonzero homogeneous harmonic polynomials have a common null direction
on which their product is nonzero. -/
theorem exists_complexNullCone_eval_mul_ne_zero_of_homogeneous_harmonic
    {p q : MvPolynomial (Fin 3) ℂ} {n m : ℕ}
    (hp : p.IsHomogeneous n) (hq : q.IsHomogeneous m)
    (hpHarm : ∑ i, pderiv i (pderiv i p) = 0) (hqHarm : ∑ i, pderiv i (pderiv i q) = 0)
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) : ∃ z ∈ complexNullCone, (p * q).eval z ≠ 0 :=
  exists_complexNullCone_eval_mul_ne_zero
    (exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic hp hpHarm hp₀)
    (exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic hq hqHarm hq₀)

end Isomerization
