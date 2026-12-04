import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

open scoped BigOperators

namespace Isomerization

/-- Opposite orders minimize the trace of the product over all orthogonal conjugations. -/
theorem trace_diagonal_rearrangement_min (b q : Fin 3 → ℝ) (hb : Monotone b) (hq : Antitone q)
    (U : Matrix (Fin 3) (Fin 3) ℝ) (hUU : U * U.transpose = 1) (hUtU : U.transpose * U = 1) :
    (∑ i, b i * q i) ≤ Matrix.trace (Matrix.diagonal b * (U * Matrix.diagonal q * U.transpose)) := by
  have hrow (i : Fin 3) : ∑ j, U i j ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X i i) hUU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  have hcol (j : Fin 3) : ∑ i, U i j ^ 2 = 1 := by
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X j j) hUtU
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using h
  let x (i : Fin 3) := ∑ j, U i j ^ 2 * q j
  have hTrace : Matrix.trace (Matrix.diagonal b * (U * Matrix.diagonal q * U.transpose)) = ∑ i, b i * x i := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
    congr 1
    dsimp only [x]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
  have hMass : ∑ i, x i = ∑ j, q j := by
    unfold x
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hcol, one_mul]
  have hTop : x 0 ≤ q 0 := calc
    _ ≤ ∑ j, U 0 j ^ 2 * q 0 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hq (Fin.zero_le j)) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hrow, one_mul]
  have hBottom : q 2 ≤ x 2 := calc
    _ = ∑ j, U 2 j ^ 2 * q 2 := by rw [← Finset.sum_mul, hrow, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hq (Fin.le_last j)) (sq_nonneg _)
  have h₁ := mul_nonneg (sub_nonneg.mpr (hb (show (0 : Fin 3) ≤ 1 by decide))) (sub_nonneg.mpr hTop)
  have h₂ := mul_nonneg (sub_nonneg.mpr (hb (show (1 : Fin 3) ≤ 2 by decide))) (sub_nonneg.mpr hBottom)
  rw [hTrace]
  suffices h : (∑ i, b i * x i) - (∑ i, b i * q i) =
      (b 1 - b 0) * (q 0 - x 0) + (b 2 - b 1) * (x 2 - q 2) by
    linarith only [h, h₁, h₂]
  simp only [Fin.sum_univ_three] at hMass ⊢
  linear_combination b 1 * hMass

private theorem endpoints_lt_of_monotone_sum_zero (b : Fin 3 → ℝ) (hb : Monotone b)
    (hSum : ∑ i, b i = 0) (hNonzero : b ≠ 0) : b 0 < b 2 := by
  have h₁ := hb (show (0 : Fin 3) ≤ 1 by decide)
  have h₂ := hb (show (1 : Fin 3) ≤ 2 by decide)
  simp only [Fin.sum_univ_three] at hSum
  by_contra! h
  have h0 : b 0 = 0 := by linarith only [h₁, h₂, h, hSum]
  have h1 : b 1 = 0 := by linarith only [h₁, h₂, h, hSum]
  have h2 : b 2 = 0 := by linarith only [h₁, h₂, h, hSum]
  apply hNonzero
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Two nonzero traceless spectra paired in opposite order have strictly negative trace. -/
theorem trace_diagonal_opposite_lt_zero (b q : Fin 3 → ℝ) (hb : Monotone b) (hq : Antitone q)
    (hbTrace : ∑ i, b i = 0) (hqTrace : ∑ i, q i = 0) (hbNonzero : b ≠ 0) (hqNonzero : q ≠ 0) :
    (∑ i, b i * q i) < 0 := by
  have hb02 := endpoints_lt_of_monotone_sum_zero b hb hbTrace hbNonzero
  have hq02 : q 2 < q 0 := by
    have hNeg : (fun i => -q i) ≠ 0 := by
      intro h
      apply hqNonzero
      funext i
      exact neg_eq_zero.mp (congrFun h i)
    have h := endpoints_lt_of_monotone_sum_zero (fun i => -q i)
      (fun _ _ hij => neg_le_neg (hq hij)) (by rw [Finset.sum_neg_distrib, hqTrace, neg_zero]) hNeg
    exact neg_lt_neg_iff.mp h
  have h₁ : (b 1 - b 0) * (q 1 - q 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hb (show (0 : Fin 3) ≤ 1 by decide)))
      (sub_nonpos.mpr (hq (show (0 : Fin 3) ≤ 1 by decide)))
  have h₂ : (b 2 - b 1) * (q 2 - q 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hb (show (1 : Fin 3) ≤ 2 by decide)))
      (sub_nonpos.mpr (hq (show (1 : Fin 3) ≤ 2 by decide)))
  have h₃ : (b 2 - b 0) * (q 2 - q 0) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hb02) (sub_neg.mpr hq02)
  have hSum : 3 * (∑ i, b i * q i) = (b 1 - b 0) * (q 1 - q 0) +
      (b 2 - b 1) * (q 2 - q 1) + (b 2 - b 0) * (q 2 - q 0) := by
    simp only [Fin.sum_univ_three] at hbTrace ⊢
    linear_combination (q 0 + q 1 + q 2) * hbTrace
  linarith only [h₁, h₂, h₃, hSum]

/-- Sorting the shared eigenvectors lexicographically resolves both orders, including ties. -/
theorem exists_perm_monotone_antitone_of_paired_opposite {n : ℕ} (b q : Fin n → ℝ)
    (hOpposite : ∀ i j, (b i - b j) * (q i - q j) ≤ 0) :
    ∃ p : Equiv.Perm (Fin n), Monotone (b ∘ p) ∧ Antitone (q ∘ p) := by
  let key (i : Fin n) : Lex (ℝ × ℝ) := toLex (b i, -q i)
  let p := Tuple.sort key
  have hSort : Monotone (key ∘ p) := Tuple.monotone_sort key
  have hPair {i j : Fin n} (hij : i ≤ j) : b (p i) < b (p j) ∨
      b (p i) = b (p j) ∧ -q (p i) ≤ -q (p j) :=
    Prod.Lex.toLex_le_toLex.mp (hSort hij)
  refine ⟨p, fun i j hij => (hPair hij).elim le_of_lt (fun h => h.1.le), ?_⟩
  intro i j hij
  rcases hPair hij with hlt | ⟨_, hq⟩
  · by_contra! h
    exact (not_lt_of_ge (hOpposite (p i) (p j))) (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr h))
  · exact neg_le_neg_iff.mp hq

/-- Pairwise opposite eigenvalue increments suffice for the global trace minimum. -/
theorem trace_diagonal_rearrangement_min_of_paired_opposite (b q : Fin 3 → ℝ)
    (hOpposite : ∀ i j, (b i - b j) * (q i - q j) ≤ 0) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hUU : U * U.transpose = 1) (hUtU : U.transpose * U = 1) :
    (∑ i, b i * q i) ≤ Matrix.trace (Matrix.diagonal b * (U * Matrix.diagonal q * U.transpose)) := by
  obtain ⟨p, hb, hq⟩ := exists_perm_monotone_antitone_of_paired_opposite b q hOpposite
  let V := U.submatrix p p
  have hTranspose : V.transpose = U.transpose.submatrix p p := rfl
  have hV : V * V.transpose = 1 := by
    rw [hTranspose]
    dsimp only [V]
    rw [Matrix.submatrix_mul_equiv U U.transpose p p p, hUU, Matrix.submatrix_one_equiv]
  have hVt : V.transpose * V = 1 := by
    rw [hTranspose]
    dsimp only [V]
    rw [Matrix.submatrix_mul_equiv U.transpose U p p p, hUtU, Matrix.submatrix_one_equiv]
  have hReindex : Matrix.diagonal (b ∘ p) * (V * Matrix.diagonal (q ∘ p) * V.transpose) =
      (Matrix.diagonal b * (U * Matrix.diagonal q * U.transpose)).submatrix p p := by
    rw [hTranspose, ← Matrix.submatrix_diagonal_equiv b p, ← Matrix.submatrix_diagonal_equiv q p]
    simp only [V, Matrix.submatrix_mul_equiv]
  have hTrace (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix.trace (X.submatrix p p) = Matrix.trace X :=
    Equiv.sum_comp p (fun i => X i i)
  have hSum : (∑ i, (b ∘ p) i * (q ∘ p) i) = ∑ i, b i * q i :=
    Equiv.sum_comp p (fun i => b i * q i)
  have h := trace_diagonal_rearrangement_min (b ∘ p) (q ∘ p) hb hq V hV hVt
  rwa [hReindex, hTrace, hSum] at h

/-- Nonzero traceless spectra with pairwise opposite increments have negative trace. -/
theorem trace_diagonal_paired_opposite_lt_zero (b q : Fin 3 → ℝ)
    (hOpposite : ∀ i j, (b i - b j) * (q i - q j) ≤ 0)
    (hbTrace : ∑ i, b i = 0) (hqTrace : ∑ i, q i = 0) (hbNonzero : b ≠ 0) (hqNonzero : q ≠ 0) :
    (∑ i, b i * q i) < 0 := by
  obtain ⟨p, hb, hq⟩ := exists_perm_monotone_antitone_of_paired_opposite b q hOpposite
  have hNonzero (f : Fin 3 → ℝ) (hf : f ≠ 0) : f ∘ p ≠ 0 := by
    intro h
    apply hf
    funext i
    obtain ⟨j, rfl⟩ := p.surjective i
    exact congrFun h j
  have hbs : ∑ i, (b ∘ p) i = 0 := (Equiv.sum_comp p b).trans hbTrace
  have hqs : ∑ i, (q ∘ p) i = 0 := (Equiv.sum_comp p q).trans hqTrace
  have h := trace_diagonal_opposite_lt_zero (b ∘ p) (q ∘ p) hb hq hbs hqs
    (hNonzero b hbNonzero) (hNonzero q hqNonzero)
  exact (Equiv.sum_comp p (fun i => b i * q i)) ▸ h

private theorem trace_conjugation_orthogonal (W X : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.transpose * W = 1) : Matrix.trace (W * X * W.transpose) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm (W * X) W.transpose, ← mul_assoc, hW, one_mul]

private theorem trace_mul_orthogonal_conjugates (W X Y : Matrix (Fin 3) (Fin 3) ℝ)
    (hW : W.transpose * W = 1) :
    Matrix.trace ((W * X * W.transpose) * (W * Y * W.transpose)) = Matrix.trace (X * Y) := by
  calc
    _ = Matrix.trace (W * (X * (W.transpose * W) * Y) * W.transpose) := by
      congr 1
      noncomm_ring
    _ = _ := by rw [hW, mul_one, trace_conjugation_orthogonal W _ hW]

/-- Pairwise opposite eigenvalues in a common orthogonal eigenbasis minimize the trace orbit. -/
theorem traceOrbit_min_of_paired_opposite (B D W : Matrix (Fin 3) (Fin 3) ℝ) (b d : Fin 3 → ℝ)
    (hWWt : W * W.transpose = 1) (hWtW : W.transpose * W = 1)
    (hB : B = W * Matrix.diagonal b * W.transpose) (hD : D = W * Matrix.diagonal d * W.transpose)
    (hOpposite : ∀ i j, (b i - b j) * (d i - d j) ≤ 0) (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hUUt : U * U.transpose = 1) (hUtU : U.transpose * U = 1) :
    Matrix.trace (B * D) ≤ Matrix.trace (B * (U * D * U.transpose)) := by
  let V := W.transpose * (U * W)
  have hVt : V.transpose = W.transpose * (U.transpose * W) := by
    simp only [V, Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  have hVVt : V * V.transpose = 1 := by
    rw [hVt]
    dsimp only [V]
    calc
      _ = W.transpose * (U * (W * W.transpose) * U.transpose) * W := by noncomm_ring
      _ = _ := by rw [hWWt, mul_one, hUUt, mul_one, hWtW]
  have hVtV : V.transpose * V = 1 := by
    rw [hVt]
    dsimp only [V]
    calc
      _ = W.transpose * (U.transpose * (W * W.transpose) * U) * W := by noncomm_ring
      _ = _ := by rw [hWWt, mul_one, hUtU, mul_one, hWtW]
  have hWV : W * V = U * W := by
    dsimp only [V]
    rw [← mul_assoc, hWWt, one_mul]
  have hRot : U * D * U.transpose = W * (V * Matrix.diagonal d * V.transpose) * W.transpose := by
    rw [hD]
    calc
      _ = (U * W) * Matrix.diagonal d * (U * W).transpose := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = _ := by
        rw [← hWV, Matrix.transpose_mul]
        noncomm_ring
  calc
    _ = ∑ i, b i * d i := by
      rw [hB, hD, trace_mul_orthogonal_conjugates W _ _ hWtW, Matrix.diagonal_mul_diagonal', Matrix.trace_diagonal]
    _ ≤ Matrix.trace (Matrix.diagonal b * (V * Matrix.diagonal d * V.transpose)) :=
      trace_diagonal_rearrangement_min_of_paired_opposite b d hOpposite V hVVt hVtV
    _ = _ := by rw [hB, hRot, trace_mul_orthogonal_conjugates W _ _ hWtW]

/-- The trace at the opposite pairing is strictly negative for nonzero traceless matrices. -/
theorem trace_mul_lt_zero_of_traceless_paired_opposite (B D W : Matrix (Fin 3) (Fin 3) ℝ) (b d : Fin 3 → ℝ)
    (hWtW : W.transpose * W = 1)
    (hB : B = W * Matrix.diagonal b * W.transpose) (hD : D = W * Matrix.diagonal d * W.transpose)
    (hOpposite : ∀ i j, (b i - b j) * (d i - d j) ≤ 0)
    (hBTrace : Matrix.trace B = 0) (hDTrace : Matrix.trace D = 0) (hBNe : B ≠ 0) (hDNe : D ≠ 0) :
    Matrix.trace (B * D) < 0 := by
  have hbTrace : ∑ i, b i = 0 := by
    simpa only [hB, trace_conjugation_orthogonal W _ hWtW, Matrix.trace_diagonal] using hBTrace
  have hdTrace : ∑ i, d i = 0 := by
    simpa only [hD, trace_conjugation_orthogonal W _ hWtW, Matrix.trace_diagonal] using hDTrace
  have hb : b ≠ 0 := by
    intro h
    apply hBNe
    rw [hB, h]
    change W * Matrix.diagonal (fun _ : Fin 3 => (0 : ℝ)) * W.transpose = 0
    rw [Matrix.diagonal_zero, mul_zero, zero_mul]
  have hd : d ≠ 0 := by
    intro h
    apply hDNe
    rw [hD, h]
    change W * Matrix.diagonal (fun _ : Fin 3 => (0 : ℝ)) * W.transpose = 0
    rw [Matrix.diagonal_zero, mul_zero, zero_mul]
  rw [hB, hD, trace_mul_orthogonal_conjugates W _ _ hWtW, Matrix.diagonal_mul_diagonal', Matrix.trace_diagonal]
  exact trace_diagonal_paired_opposite_lt_zero b d hOpposite hbTrace hdTrace hb hd

end Isomerization
