import Isomerization.QuadrupoleDistinctFrames
import Isomerization.QuadrupoleRepeatedFibre
import Isomerization.SpatialAxialSignature

open Set
open scoped Matrix BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

/-- A symmetric real three-dimensional tensor admits an oriented
orthonormal eigenbasis with its eigenvalues in increasing order. -/
theorem exists_proper_ascending_diagonalization (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ = Q) :
    ∃ (Z : SpatialSO3) (a b c : ℝ), a ≤ b ∧ b ≤ c ∧
      Q = Z.val * Matrix.diagonal ![a,b,c] * Z.valᵀ := by
  obtain ⟨W, l, _, hW, _⟩ := exists_proper_jointDiagonalization Q Q hQ hQ (Commute.refl Q)
  obtain ⟨p, hOrder, _⟩ := exists_perm_monotone_antitone_of_paired_opposite l (fun i => -l i) (by
    intro i j
    nlinarith only [sq_nonneg (l i - l j)])
  obtain ⟨Z, hZ⟩ := exists_proper_reindexed_diagonal W l p
  let v := l ∘ p
  have hv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨Z, v 0, v 1, v 2, hOrder (by decide : (0 : Fin 3) ≤ 1), hOrder (by decide : (1 : Fin 3) ≤ 2), ?_⟩
  calc
    Q = Z.val * Matrix.diagonal v * Z.valᵀ := hW.trans hZ
    _ = _ := congrArg (fun q => Z.val * Matrix.diagonal q * Z.valᵀ) hv

private theorem isPathConnected_quadrupole_traceRegion_axial
    (B : SpatialSO3 → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hCont : Continuous B) (hB : ∀ U, (B U)ᵀ = B U) (hBt : ∀ U, Matrix.trace (B U) = 0)
    (hBase : IsPreconnected {U | B U ≠ 0}) (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (Z : SpatialSO3) (d e : ℝ) (hde : e ≠ d)
    (hQDiag : Q = Z.val * Matrix.diagonal ![d,d,e] * Z.valᵀ)
    (Uneg Upos : SpatialSO3) (hNeg : (B Uneg).det < 0) (hPos : 0 < (B Upos).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 | traceOrbit (B p.1) Q p.2 < 0} := by
  have hChoose : ∃ U : SpatialSO3, 0 < (e - d) * (B U).det := by
    rcases lt_or_gt_of_ne hde with hl | hr
    · exact ⟨Uneg, mul_pos_of_neg_of_neg (sub_neg.mpr hl) hNeg⟩
    · exact ⟨Upos, mul_pos (sub_pos.mpr hr) hPos⟩
  obtain ⟨U, hU⟩ := hChoose
  have hActive : B U ≠ 0 := by
    intro hZero
    simp [hZero] at hU
  obtain ⟨W, a, b, c, hW, hSum, ha, hb, hc⟩ :=
    exists_proper_axialSignature (B U) (e - d) (hB U) (hBt U) hU
  have hRef := isPathConnected_axialQuadrupoleTraceFibre hSum ha hb hc
  have hFibre : IsPathConnected {V | traceOrbit (B U) Q V < 0} := by
    rw [hW, hQDiag]
    exact isPathConnected_traceOrbit_changeFrames _ _ W Z hRef
  exact isPathConnected_quadrupole_traceRegion_of_fibre B Q hCont hB hBt hQ hQt hQn hBase U hActive hFibre

/-- All spectral types of nonzero real traceless symmetric quadrupoles are
covered when the active Hessian base is preconnected and its determinant
takes both signs. -/
theorem isPathConnected_quadrupole_traceRegion_allSpectra
    (B : SpatialSO3 → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hCont : Continuous B) (hB : ∀ U, (B U)ᵀ = B U) (hBt : ∀ U, Matrix.trace (B U) = 0)
    (hBase : IsPreconnected {U | B U ≠ 0}) (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (Uneg Upos : SpatialSO3) (hNeg : (B Uneg).det < 0) (hPos : 0 < (B Upos).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 | traceOrbit (B p.1) Q p.2 < 0} := by
  obtain ⟨Z, a, b, c, hab, hbc, hDiag⟩ := exists_proper_ascending_diagonalization Q hQ
  rcases lt_or_eq_of_le hab with hab' | hab'
  · rcases lt_or_eq_of_le hbc with hbc' | hbc'
    · exact isPathConnected_quadrupole_traceRegion_of_det_signs B Q hCont hB hBt hBase hQ hQt hQn
        Z a b c hab' hbc' hDiag Uneg Upos hNeg hPos
    · subst c
      let p := Equiv.swap (0 : Fin 3) 2
      obtain ⟨Z', hZ'⟩ := exists_proper_reindexed_diagonal Z (![a,b,b]) p
      have hVec : ![a,b,b] ∘ p = ![b,b,a] := by
        funext i
        fin_cases i <;> simp [p, Equiv.swap_apply_def]
      rw [hVec] at hZ'
      exact isPathConnected_quadrupole_traceRegion_axial B Q hCont hB hBt hBase hQ hQt hQn
        Z' b a hab'.ne (hDiag.trans hZ') Uneg Upos hNeg hPos
  · subst b
    rcases lt_or_eq_of_le hbc with hac | hac
    · exact isPathConnected_quadrupole_traceRegion_axial B Q hCont hB hBt hBase hQ hQt hQn
        Z a c hac.ne' hDiag Uneg Upos hNeg hPos
    · subst c
      have ht : Matrix.trace (Matrix.diagonal ![a,a,a]) = 0 :=
        (trace_orbit_tensor (Matrix.diagonal ![a,a,a]) Z).symm.trans (hDiag.symm ▸ hQt)
      have ha : a = 0 := by
        rw [Matrix.trace_diagonal, Fin.sum_univ_three] at ht
        change a + a + a = 0 at ht
        linarith only [ht]
      have hZero : (![0,0,0] : Fin 3 → ℝ) = 0 := by
        funext i
        fin_cases i <;> rfl
      apply (hQn ?_).elim
      rw [hDiag, ha, hZero]
      change Z.val * Matrix.diagonal (fun _ : Fin 3 => (0 : ℝ)) * Z.valᵀ = 0
      rw [Matrix.diagonal_zero, mul_zero, zero_mul]

/-- Labelled quadrupole connectivity in laboratory coordinates, given the
zero-set and determinant-sign properties of the body Hessian. -/
theorem isPathConnected_quadrupole_bodyFrames_allSpectra (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hH : Continuous H) (hZeros : {z | H z = 0}.Countable)
    (hSym : ∀ z, (H z)ᵀ = H z) (hTrace : ∀ z, Matrix.trace (H z) = 0)
    (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (zneg zpos : UnitSpatialSphere) (hNeg : (H zneg).det < 0) (hPos : 0 < (H zpos).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField e H p.1) Q p.2 < 0} := by
  obtain ⟨Uneg, hUneg⟩ := axis_surjective e zneg
  obtain ⟨Upos, hUpos⟩ := axis_surjective e zpos
  refine isPathConnected_quadrupole_traceRegion_allSpectra (rotatedHessianField e H) Q
    (continuous_rotatedHessianField e hH) (fun U => transpose_orbit _ (hSym _) U)
    (fun U => (rotatedHessianField_trace e H U).trans (hTrace _))
    (isPathConnected_nonzero_rotatedHessianField e hH hZeros).isConnected.isPreconnected
    hQ hQt hQn Uneg⁻¹ Upos⁻¹ ?_ ?_
  · simpa only [rotatedHessianField_det, inv_inv, hUneg] using hNeg
  · simpa only [rotatedHessianField_det, inv_inv, hUpos] using hPos

end Isomerization.SpatialSO3
