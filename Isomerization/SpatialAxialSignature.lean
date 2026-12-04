import Isomerization.SpatialSaddleSpectrum

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- The sign of the scaled determinant identifies the two negative directions of a scaled traceless matrix. -/
theorem exists_proper_axialSignature (B : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ)
    (hSym : Bᵀ = B) (hTrace : Matrix.trace B = 0) (hSign : 0 < s * B.det) :
    ∃ (W : SpatialSO3) (a b c : ℝ),
      B = W.val * Matrix.diagonal ![a, b, c] * W.valᵀ ∧ a + b + c = 0 ∧
        s * a < 0 ∧ s * b < 0 ∧ 0 ≤ s * c := by
  obtain ⟨U, b, _, hDiag, _⟩ := exists_proper_jointDiagonalization B B hSym hSym (Commute.refl B)
  obtain ⟨hOrth, hOrient⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp U.property
  have hUtU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hOrth
  have hbTrace : ∑ i, b i = 0 := by
    rwa [hDiag, Matrix.trace_mul_cycle, hUtU, one_mul, Matrix.trace_diagonal] at hTrace
  have hbDet : B.det = ∏ i, b i := by
    rw [hDiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hOrient, one_mul, mul_one]
  let p := Tuple.sort (fun i => s * b i)
  let d := b ∘ p
  have hSort : Monotone (fun i => s * d i) := Tuple.monotone_sort (fun i => s * b i)
  have h₁ := hSort (show (0 : Fin 3) ≤ 1 by decide)
  have h₂ := hSort (show (1 : Fin 3) ≤ 2 by decide)
  have hSum : d 0 + d 1 + d 2 = 0 := by
    have h : ∑ i, d i = 0 := (Equiv.sum_comp p b).trans hbTrace
    simpa only [Fin.sum_univ_three] using h
  have hDet : B.det = d 0 * d 1 * d 2 := by
    have h : B.det = ∏ i, d i := hbDet.trans (Equiv.prod_comp p b).symm
    simpa only [Fin.prod_univ_three] using h
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hSign
    exact (lt_irrefl 0) hSign
  have hScaledSum : s * d 0 + s * d 1 + s * d 2 = 0 := by
    rw [← mul_add, ← mul_add, hSum, mul_zero]
  have hProduct : 0 < (s * d 0) * (s * d 1) * (s * d 2) := calc
    0 < s ^ 2 * (s * (d 0 * d 1 * d 2)) := mul_pos (sq_pos_of_ne_zero hs) (hDet ▸ hSign)
    _ = _ := by ring
  have hLast : 0 < s * d 2 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (h₁.trans (h₂.trans h)) (h₂.trans h)) h)) hProduct
  have hFirst : s * d 0 < 0 := by
    by_contra! h
    linarith only [h, h₁, hLast, hScaledSum]
  have hMiddle : s * d 1 < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hFirst.le h) hLast.le)) hProduct
  have hVector : d = ![d 0, d 1, d 2] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨W, hW⟩ := exists_proper_reindexed_diagonal U b p
  exact ⟨W, d 0, d 1, d 2, hDiag.trans (hVector ▸ hW), hSum, hFirst, hMiddle, hLast.le⟩

end Isomerization.SpatialSO3
