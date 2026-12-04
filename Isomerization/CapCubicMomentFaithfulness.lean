import Isomerization.CapMomentKernelStep

open scoped Matrix ComplexOrder Kronecker

namespace Isomerization

private theorem cubicNullPair {x y v w : ℂ}
    (h : ∀ t : ℂ, t ^ 2 = -1 → x - 3 * w + t * (3 * v - y) = 0) :
    x = 3 * w ∧ y = 3 * v := by
  have hp := h Complex.I Complex.I_sq
  have hm := h (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  have hx : x = 3 * w := by linear_combination (hp + hm) / 2
  have hz : Complex.I * (3 * v - y) = 0 := by simpa only [hx, sub_self, zero_add] using hp
  exact ⟨hx, (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)).symm⟩

/-- A fully symmetric trace-free cubic over the complex numbers is determined
by its restriction to the quadratic null cone. -/
theorem cubicMoment_coeff_eq_zero_of_complexNullCone (a : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hSwap₁ : ∀ i j k, a i j k = a j i k) (hSwap₂ : ∀ i j k, a i j k = a i k j)
    (hTrace : ∀ i, ∑ j, a i j j = 0)
    (hZero : ∀ z ∈ complexNullCone, ∑ i, ∑ j, ∑ k, z i * z j * z k * a i j k = 0) :
    ∀ i j k, a i j k = 0 := by
  have hs (j k : Fin 3) : ∀ i, a i j k = a i k j := fun i => hSwap₂ i j k
  have hForm (z : Fin 3 → ℂ) :
      (∑ i, ∑ j, ∑ k, z i * z j * z k * a i j k) =
        z 0 ^ 3 * a 0 0 0 + z 1 ^ 3 * a 1 1 1 + z 2 ^ 3 * a 2 2 2 +
        3 * z 0 ^ 2 * z 1 * a 0 0 1 + 3 * z 0 ^ 2 * z 2 * a 0 0 2 +
        3 * z 0 * z 1 ^ 2 * a 0 1 1 + 3 * z 1 ^ 2 * z 2 * a 1 1 2 +
        3 * z 0 * z 2 ^ 2 * a 0 2 2 + 3 * z 1 * z 2 ^ 2 * a 1 2 2 +
        6 * z 0 * z 1 * z 2 * a 0 1 2 := by
    simp only [Fin.sum_univ_three, hSwap₁ 1 0, hSwap₁ 2 0, hSwap₁ 2 1, hs 1 0, hs 2 0, hs 2 1]
    ring
  have cube (t : ℂ) (ht : t ^ 2 = -1) : t ^ 3 = -t := by
    rw [pow_succ, ht, neg_one_mul]
  have h01 := cubicNullPair (x := a 0 0 0) (y := a 1 1 1) (v := a 0 0 1) (w := a 0 1 1)
    fun t ht => by
      have hn : ![1, t, 0] ∈ complexNullCone := by simp [complexNullCone, Fin.sum_univ_three, ht]
      have h := hZero _ hn
      simp [hForm, ht, cube t ht] at h
      linear_combination h
  have h02 := cubicNullPair (x := a 0 0 0) (y := a 2 2 2) (v := a 0 0 2) (w := a 0 2 2)
    fun t ht => by
      have hn : ![1, 0, t] ∈ complexNullCone := by simp [complexNullCone, Fin.sum_univ_three, ht]
      have h := hZero _ hn
      simp [hForm, ht, cube t ht] at h
      linear_combination h
  have h12 := cubicNullPair (x := a 1 1 1) (y := a 2 2 2) (v := a 1 1 2) (w := a 1 2 2)
    fun t ht => by
      have hn : ![0, 1, t] ∈ complexNullCone := by simp [complexNullCone, Fin.sum_univ_three, ht]
      have h := hZero _ hn
      simp [hForm, ht, cube t ht] at h
      linear_combination h
  have hT₀ : a 0 0 0 + a 0 1 1 + a 0 2 2 = 0 := by
    simpa only [Fin.sum_univ_three] using hTrace 0
  have hT₁ : a 0 0 1 + a 1 1 1 + a 1 2 2 = 0 := by
    simpa only [Fin.sum_univ_three, hSwap₁ 1 0, hs 1 0] using hTrace 1
  have hT₂ : a 0 0 2 + a 1 1 2 + a 2 2 2 = 0 := by
    simpa only [Fin.sum_univ_three, hSwap₁ 2 0, hSwap₁ 2 1, hs 2 0, hs 2 1] using hTrace 2
  have h000 : a 0 0 0 = 0 := by linear_combination (3 * hT₀ + h01.1 + h02.1) / 5
  have h111 : a 1 1 1 = 0 := by linear_combination (3 * hT₁ + h01.2 + h12.1) / 5
  have h222 : a 2 2 2 = 0 := by linear_combination (3 * hT₂ + h02.2 + h12.2) / 5
  have h001 : a 0 0 1 = 0 := by linear_combination (h111 - h01.2) / 3
  have h002 : a 0 0 2 = 0 := by linear_combination (h222 - h02.2) / 3
  have h011 : a 0 1 1 = 0 := by linear_combination (h000 - h01.1) / 3
  have h112 : a 1 1 2 = 0 := by linear_combination (h222 - h12.2) / 3
  have h022 : a 0 2 2 = 0 := by linear_combination (h000 - h02.1) / 3
  have h122 : a 1 2 2 = 0 := by linear_combination (h111 - h12.1) / 3
  have h012 : a 0 1 2 = 0 := by
    have hn : ![3, 5 * Complex.I, 4] ∈ complexNullCone := by
      change (∑ i : Fin 3, (![3, 5 * Complex.I, 4] : Fin 3 → ℂ) i ^ 2) = 0
      rw [Fin.sum_univ_three]
      change (3 : ℂ) ^ 2 + (5 * Complex.I) ^ 2 + 4 ^ 2 = 0
      norm_num [mul_pow, Complex.I_sq]
    have h := hZero _ hn
    have hTerm : (6 * 3 * (5 * Complex.I) * 4) * a 0 1 2 = 0 := by
      simpa [hForm, h000, h111, h222, h001, h002, h011, h112, h022, h122] using h
    have hNe : (6 * 3 * (5 * Complex.I) * 4) ≠ 0 := by norm_num [mul_eq_zero, Complex.I_ne_zero]
    exact (mul_eq_zero.mp hTerm).resolve_left hNe
  have hIndex (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  intro i j k
  rcases hIndex i with rfl | rfl | rfl <;> rcases hIndex j with rfl | rfl | rfl <;>
    rcases hIndex k with rfl | rfl | rfl <;>
    simp only [hSwap₁ 1 0, hSwap₁ 2 0, hSwap₁ 2 1, hs 1 0, hs 2 0, hs 2 1,
      h000, h111, h222, h001, h002, h011, h112, h022, h122, h012]

/-- Null-cone vanishing of a symmetric trace-free matrix cubic on a fixed
vector implies that every tensor component annihilates the vector. -/
theorem cubicMoment_mulVec_eq_zero_of_complexNullCone {a b : Type*} [Fintype b]
    (A : Fin 3 → Fin 3 → Fin 3 → Matrix a b ℂ) (v : b → ℂ)
    (hSwap₁ : ∀ i j k, A i j k = A j i k) (hSwap₂ : ∀ i j k, A i j k = A i k j)
    (hTrace : ∀ i, ∑ j, A i j j = 0)
    (hZero : ∀ z ∈ complexNullCone, (∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k) *ᵥ v = 0) :
    ∀ i j k, A i j k *ᵥ v = 0 := by
  intro i j k
  funext p
  refine cubicMoment_coeff_eq_zero_of_complexNullCone (fun r s t => (A r s t *ᵥ v) p)
    (fun r s t => congrArg (fun M => (M *ᵥ v) p) (hSwap₁ r s t))
    (fun r s t => congrArg (fun M => (M *ᵥ v) p) (hSwap₂ r s t)) ?_ ?_ i j k
  · intro r
    have ht : (∑ j, A r j j) *ᵥ v = 0 := by rw [hTrace, Matrix.zero_mulVec]
    simpa only [Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply] using congrFun ht p
  · intro z hz
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] using congrFun (hZero z hz) p

/-- A positive definite real combination of the opposite Hermitian dipole
pencil lets the null-cone identity detect every cubic moment on each slice. -/
theorem cubicMoment_kronecker_pencil_annihilates_slices
    {a b : Type*} [Fintype a] [Fintype b]
    (A : Fin 3 → Fin 3 → Fin 3 → Matrix a a ℂ)
    (hSwap₁ : ∀ i j k, A i j k = A j i k) (hSwap₂ : ∀ i j k, A i j k = A i k j)
    (hTrace : ∀ i, ∑ j, A i j j = 0)
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef) (v : a × b → ℂ)
    (hZero : ∀ z ∈ complexNullCone, ((∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k) ⊗ₖ B z) *ᵥ v = 0) :
    ∀ i j k l, A i j k *ᵥ (fun p => v (p, l)) = 0 := by
  let T (z : Fin 3 → ℂ) := ∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k
  have hCoord (i : Fin 3) : AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => z i) Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticOnNhd _
  have hT (p q : a) : AnalyticOnNhd ℂ (fun z => T z p q) Set.univ := by
    simp only [T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.univ.analyticOnNhd_fun_sum fun i _ =>
      Finset.univ.analyticOnNhd_fun_sum fun j _ =>
        Finset.univ.analyticOnNhd_fun_sum fun k _ =>
          (((hCoord i).mul (hCoord j)).mul (hCoord k)).mul analyticOnNhd_const
  have hSlices := capMoment_slices_eq_zero_on_complexNullCone T hT B hB d hd v hZero
  intro i j k l
  exact cubicMoment_mulVec_eq_zero_of_complexNullCone A (fun p => v (p, l))
    hSwap₁ hSwap₂ hTrace (hSlices l) i j k

end Isomerization
