import Isomerization.SpatialJointDiagonalization
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

/-- The determinant has a zero between opposite signs on a preconnected set. -/
theorem exists_det_eq_zero_of_sign_crossing {X : Type*} [TopologicalSpace X] {s : Set X}
    (B : X → Matrix (Fin 3) (Fin 3) ℝ) (hs : IsPreconnected s) (hCont : ContinuousOn B s)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hxNeg : (B x).det < 0) (hyPos : 0 < (B y).det) :
    ∃ z ∈ s, (B z).det = 0 := by
  have hDet : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.det) := continuous_id.matrix_det
  exact hs.intermediate_value hx hy (hDet.comp_continuousOn hCont) ⟨hxNeg.le, hyPos.le⟩

namespace SpatialSO3

/-- Reordering eigenvectors can be done in a proper frame by changing their simultaneous sign. -/
theorem exists_proper_reindexed_diagonal (W : SpatialSO3) (b : Fin 3 → ℝ) (p : Equiv.Perm (Fin 3)) :
    ∃ V : SpatialSO3, W.val * Matrix.diagonal b * W.valᵀ = V.val * Matrix.diagonal (b ∘ p) * V.valᵀ := by
  let U := W.val.submatrix id p
  have hUt : Uᵀ = W.valᵀ.submatrix p id := rfl
  have hW : W.val * W.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp W.property).1
  have hU : U * Uᵀ = 1 := by
    rw [hUt]
    dsimp only [U]
    rw [Matrix.submatrix_mul_equiv W.val W.valᵀ id p id, hW, Matrix.submatrix_id_id]
  have hConj : W.val * Matrix.diagonal b * W.valᵀ = U * Matrix.diagonal (b ∘ p) * Uᵀ := by
    rw [hUt, ← Matrix.submatrix_diagonal_equiv b p]
    simp only [U, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have hDetSq : U.det * U.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hU
  have hDet : U.det = 1 ∨ U.det = -1 := by
    rcases mul_eq_zero.mp (show (U.det - 1) * (U.det + 1) = 0 by nlinarith only [hDetSq]) with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  rcases hDet with hDet | hDet
  · have hProper : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr hU, hDet⟩
    exact ⟨⟨U, hProper⟩, hConj⟩
  · have hProper : -U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      apply Matrix.mem_specialOrthogonalGroup_iff.mpr
      refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
      · simpa only [Matrix.transpose_neg, neg_mul_neg] using hU
      · rw [Matrix.det_neg, Fintype.card_fin, hDet]
        norm_num
    refine ⟨⟨-U, hProper⟩, ?_⟩
    simpa only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg] using hConj

private theorem sorted_saddleSpectrum (b : Fin 3 → ℝ) (hb : Monotone b)
    (hTrace : ∑ i, b i = 0) (hDet : ∏ i, b i = 0) (hNe : b ≠ 0) :
    ∃ g : ℝ, 0 < g ∧ b = ![-g, 0, g] := by
  have h₁ := hb (show (0 : Fin 3) ≤ 1 by decide)
  have h₂ := hb (show (1 : Fin 3) ≤ 2 by decide)
  simp only [Fin.sum_univ_three] at hTrace
  simp only [Fin.prod_univ_three] at hDet
  have hMid : b 1 = 0 := by
    rcases mul_eq_zero.mp hDet with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · linarith only [hTrace, h₁, h₂, h0]
      · exact h1
    · linarith only [hTrace, h₁, h₂, h2]
  have hLow : b 0 = -b 2 := by linarith only [hTrace, hMid]
  have hHigh : 0 < b 2 := by
    by_contra! h
    have hZero : b 2 = 0 := by linarith only [h₂, hMid, h]
    apply hNe
    funext i
    fin_cases i
    · exact hLow.trans (neg_eq_zero.mpr hZero)
    · exact hMid
    · exact hZero
  refine ⟨b 2, hHigh, ?_⟩
  funext i
  fin_cases i
  · exact hLow
  · exact hMid
  · rfl

/-- A nonzero symmetric traceless matrix with determinant zero has a proper saddle frame. -/
theorem exists_proper_saddleSpectrum_of_det_zero (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hSym : Bᵀ = B) (hTrace : Matrix.trace B = 0) (hDet : B.det = 0) (hNe : B ≠ 0) :
    ∃ W : SpatialSO3, ∃ g : ℝ, 0 < g ∧ B = W.val * Matrix.diagonal ![g, 0, -g] * W.valᵀ := by
  obtain ⟨U, b, _, hDiag, _⟩ := exists_proper_jointDiagonalization B B hSym hSym (Commute.refl B)
  obtain ⟨hOrth, hOrient⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp U.property
  have hUtU : U.valᵀ * U.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hOrth
  have hbTrace : ∑ i, b i = 0 := by
    rwa [hDiag, Matrix.trace_mul_cycle, hUtU, one_mul, Matrix.trace_diagonal] at hTrace
  have hbDet : ∏ i, b i = 0 := by
    rwa [hDiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
      hOrient, one_mul, mul_one] at hDet
  have hbNe : b ≠ 0 := by
    intro h
    apply hNe
    rw [hDiag, h]
    change U.val * Matrix.diagonal (fun _ : Fin 3 => (0 : ℝ)) * U.valᵀ = 0
    rw [Matrix.diagonal_zero, mul_zero, zero_mul]
  let p := Tuple.sort b
  have hpNe : b ∘ p ≠ 0 := by
    intro h
    apply hbNe
    funext i
    obtain ⟨j, rfl⟩ := p.surjective i
    exact congrFun h j
  obtain ⟨g, hg, hSpec⟩ := sorted_saddleSpectrum (b ∘ p) (Tuple.monotone_sort b)
    ((Equiv.sum_comp p b).trans hbTrace) ((Equiv.prod_comp p b).trans hbDet) hpNe
  let p' := (Fin.revPerm : Equiv.Perm (Fin 3)).trans p
  have hSpec' : b ∘ p' = ![g, 0, -g] := by
    change (b ∘ p) ∘ (Fin.revPerm : Equiv.Perm (Fin 3)) = _
    rw [hSpec]
    funext i
    fin_cases i <;> rfl
  obtain ⟨W, hW⟩ := exists_proper_reindexed_diagonal U b p'
  exact ⟨W, g, hg, hDiag.trans (hSpec' ▸ hW)⟩

/-- A sign crossing in a preconnected field of nonzero symmetric traceless matrices gives a saddle. -/
theorem exists_proper_saddleSpectrum_of_det_sign_crossing {X : Type*} [TopologicalSpace X] {s : Set X}
    (B : X → Matrix (Fin 3) (Fin 3) ℝ) (hs : IsPreconnected s) (hCont : ContinuousOn B s)
    (hSym : ∀ z ∈ s, (B z)ᵀ = B z) (hTrace : ∀ z ∈ s, Matrix.trace (B z) = 0)
    (hNe : ∀ z ∈ s, B z ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    (hxNeg : (B x).det < 0) (hyPos : 0 < (B y).det) :
    ∃ z ∈ s, ∃ W : SpatialSO3, ∃ g : ℝ, 0 < g ∧ B z = W.val * Matrix.diagonal ![g, 0, -g] * W.valᵀ := by
  obtain ⟨z, hz, hDet⟩ := exists_det_eq_zero_of_sign_crossing B hs hCont hx hy hxNeg hyPos
  exact ⟨z, hz, exists_proper_saddleSpectrum_of_det_zero (B z) (hSym z hz) (hTrace z hz) hDet (hNe z hz)⟩

end SpatialSO3
end Isomerization
