import Isomerization.NegativeFibreConnectivity
import Isomerization.SpatialSO3Compact
import Isomerization.TraceOrbitCritical

open Set
open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- The trace interaction in the saddle eigenbasis, with the eigenvalues of the
quadrupole placed opposite to the saddle eigenvalues at the identity frame. -/
def saddleQuadrupoleEnergy (g a b c : ℝ) (A : SpatialSO3) : ℝ :=
  Matrix.trace (Matrix.diagonal ![g, 0, -g] * A.val * Matrix.diagonal ![a, b, c] * A.valᵀ)

theorem saddleQuadrupoleEnergy_eq_traceOrbit (g a b c : ℝ) :
    saddleQuadrupoleEnergy g a b c = traceOrbit (Matrix.diagonal ![g, 0, -g]) (Matrix.diagonal ![a, b, c]) := by
  funext A
  simp only [saddleQuadrupoleEnergy, traceOrbit, Matrix.mul_assoc]

private abbrev firstPlaneRotation : ℝ → SpatialSO3 := planeRotation 0 1 (by decide)

private abbrev secondPlaneRotation : ℝ → SpatialSO3 := planeRotation 1 2 (by decide)

/-- The half-turn reversing the first and second labelled quadrupole axes. -/
def saddleHalfTurn01 : SpatialSO3 := firstPlaneRotation Real.pi

/-- The half-turn reversing the second and third labelled quadrupole axes. -/
def saddleHalfTurn12 : SpatialSO3 := secondPlaneRotation Real.pi

theorem saddleHalfTurn01_val : saddleHalfTurn01.val = Matrix.diagonal ![-1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [saddleHalfTurn01, firstPlaneRotation, planeRotation_val, planeMatrix]

theorem saddleHalfTurn12_val : saddleHalfTurn12.val = Matrix.diagonal ![1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [saddleHalfTurn12, secondPlaneRotation, planeRotation_val, planeMatrix]

private theorem saddleQuadrupoleEnergy_rows (g a b c : ℝ) (A : SpatialSO3) :
    saddleQuadrupoleEnergy g a b c A =
      g * ((a * (A.val 0 0)^2 + b * (A.val 0 1)^2 + c * (A.val 0 2)^2) -
        (a * (A.val 2 0)^2 + b * (A.val 2 1)^2 + c * (A.val 2 2)^2)) := by
  simp [saddleQuadrupoleEnergy, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private theorem saddleQuadrupoleEnergy_firstPlane (g a b c t : ℝ) :
    saddleQuadrupoleEnergy g a b c (firstPlaneRotation t) =
      g * (b - c - (b - a) * Real.cos t ^ 2) := by
  rw [saddleQuadrupoleEnergy_rows]
  apply congrArg (fun x : ℝ => g * x)
  simp [firstPlaneRotation, planeRotation_val, planeMatrix]
  linear_combination b * Real.sin_sq_add_cos_sq t

private theorem saddleQuadrupoleEnergy_secondPlane (g a b c t : ℝ) :
    saddleQuadrupoleEnergy g a b c (secondPlaneRotation t) =
      g * (a - b - (c - b) * Real.cos t ^ 2) := by
  rw [saddleQuadrupoleEnergy_rows]
  apply congrArg (fun x : ℝ => g * x)
  simp [secondPlaneRotation, planeRotation_val, planeMatrix]
  linear_combination -b * Real.sin_sq_add_cos_sq t

private theorem joinedIn_planeRotation {S : Set SpatialSO3} {R : ℝ → SpatialSO3}
    (hR : Continuous R) (hZero : R 0 = 1) (hNeg : ∀ t, R t ∈ S) :
    JoinedIn S 1 (R Real.pi) := by
  have h : JoinedIn S (R 0) (R Real.pi) := by
    refine ⟨{ toFun := fun t => R (Real.pi * t.val)
              continuous_toFun := hR.comp (continuous_const.mul continuous_subtype_val)
              source' := ?_
              target' := ?_ }, ?_⟩
    · change R (Real.pi * 0) = R 0
      rw [mul_zero]
    · change R (Real.pi * 1) = R Real.pi
      rw [mul_one]
    · intro t
      exact hNeg _
  simpa only [hZero] using h

/-- The first half-turn has energy at most `g * (b - c)` throughout. -/
theorem joinedIn_saddleHalfTurn01 {g a b c : ℝ} (hg : 0 < g) (hab : a ≤ b) (hbc : b < c) :
    JoinedIn {A | saddleQuadrupoleEnergy g a b c A < 0} 1 saddleHalfTurn01 := by
  change JoinedIn _ 1 (firstPlaneRotation Real.pi)
  apply joinedIn_planeRotation (continuous_planeRotation 0 1 (by decide)) (planeRotation_zero 0 1 _)
  intro t
  change saddleQuadrupoleEnergy g a b c (firstPlaneRotation t) < 0
  rw [saddleQuadrupoleEnergy_firstPlane]
  exact mul_neg_of_pos_of_neg hg
    (sub_neg.mpr ((sub_neg.mpr hbc).trans_le (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))))

/-- The second half-turn has energy at most `g * (a - b)` throughout. -/
theorem joinedIn_saddleHalfTurn12 {g a b c : ℝ} (hg : 0 < g) (hab : a < b) (hbc : b ≤ c) :
    JoinedIn {A | saddleQuadrupoleEnergy g a b c A < 0} 1 saddleHalfTurn12 := by
  change JoinedIn _ 1 (secondPlaneRotation Real.pi)
  apply joinedIn_planeRotation (continuous_planeRotation 1 2 (by decide)) (planeRotation_zero 1 2 _)
  intro t
  change saddleQuadrupoleEnergy g a b c (secondPlaneRotation t) < 0
  rw [saddleQuadrupoleEnergy_secondPlane]
  exact mul_neg_of_pos_of_neg hg
    (sub_neg.mpr ((sub_neg.mpr hab).trans_le (mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg _))))

private theorem saddleQuadrupoleEnergy_mul_halfTurn12 (g a b c : ℝ) (A : SpatialSO3) :
    saddleQuadrupoleEnergy g a b c (A * saddleHalfTurn12) = saddleQuadrupoleEnergy g a b c A := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![g, 0, -g]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![a, b, c]
  let D := saddleHalfTurn12.val
  have hD : D * Q * Dᵀ = Q := by
    change saddleHalfTurn12.val * Q * saddleHalfTurn12.valᵀ = Q
    rw [saddleHalfTurn12_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  change Matrix.trace (B * (A.val * D) * Q * (A.val * D)ᵀ) = Matrix.trace (B * A.val * Q * A.valᵀ)
  rw [Matrix.transpose_mul]
  calc
    _ = Matrix.trace (B * A.val * (D * Q * Dᵀ) * A.valᵀ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hD]

/-- The translated first half-turn reaches the sign choice reversing the
first and third axes. -/
theorem joinedIn_saddleHalfTurnProduct {g a b c : ℝ} (hg : 0 < g) (hab : a < b) (hbc : b < c) :
    JoinedIn {A | saddleQuadrupoleEnergy g a b c A < 0} 1 (saddleHalfTurn01 * saddleHalfTurn12) := by
  have hCont : Continuous (fun A : SpatialSO3 => A * saddleHalfTurn12) :=
    continuous_multiplication.comp (continuous_id.prodMk continuous_const)
  have hTranslated : JoinedIn {A | saddleQuadrupoleEnergy g a b c A < 0}
      (1 * saddleHalfTurn12) (saddleHalfTurn01 * saddleHalfTurn12) := by
    refine ((joinedIn_saddleHalfTurn01 hg hab.le hbc).map hCont).mono ?_
    rintro _ ⟨A, hA, rfl⟩
    change saddleQuadrupoleEnergy g a b c (A * saddleHalfTurn12) < 0
    rwa [saddleQuadrupoleEnergy_mul_halfTurn12]
  exact (joinedIn_saddleHalfTurn12 hg hab hbc.le).trans (by simpa only [one_mul] using hTranslated)

private theorem saddleRowSquareSum (A : SpatialSO3) (i : Fin 3) :
    (A.val i 0)^2 + (A.val i 1)^2 + (A.val i 2)^2 = 1 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i)
    ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1)
  simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two] using h

private theorem saddleQuadrupoleEnergy_sub_minimum (g a b c : ℝ) (A : SpatialSO3) :
    saddleQuadrupoleEnergy g a b c A - g * (a - c) =
      g * ((b - a) * (A.val 0 1)^2 + (c - a) * (A.val 0 2)^2 +
        (c - a) * (A.val 2 0)^2 + (c - b) * (A.val 2 1)^2) := by
  rw [saddleQuadrupoleEnergy_rows]
  linear_combination g * a * saddleRowSquareSum A 0 - g * c * saddleRowSquareSum A 2

theorem saddleQuadrupoleEnergy_one (g a b c : ℝ) :
    saddleQuadrupoleEnergy g a b c 1 = g * (a - c) := by
  rw [saddleQuadrupoleEnergy_rows]
  simp

private theorem saddleHalfTurnProduct_val :
    (saddleHalfTurn01 * saddleHalfTurn12).val = Matrix.diagonal ![-1, 1, -1] := by
  change saddleHalfTurn01.val * saddleHalfTurn12.val = _
  rw [saddleHalfTurn01_val, saddleHalfTurn12_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Equality at the opposite-order energy forces one of the four oriented
sign choices when the quadrupole eigenvalues are distinct. -/
theorem eq_signFrame_of_saddleQuadrupoleEnergy_minimum {g a b c : ℝ}
    (hg : 0 < g) (hab : a < b) (hbc : b < c) {A : SpatialSO3}
    (hE : saddleQuadrupoleEnergy g a b c A = g * (a - c)) :
    A = 1 ∨ A = saddleHalfTurn01 ∨ A = saddleHalfTurn12 ∨ A = saddleHalfTurn01 * saddleHalfTurn12 := by
  have hsum := saddleQuadrupoleEnergy_sub_minimum g a b c A
  rw [hE, sub_self] at hsum
  have hzero := (mul_eq_zero.mp hsum.symm).resolve_left hg.ne'
  have hab' := sub_pos.mpr hab
  have hac' := sub_pos.mpr (hab.trans hbc)
  have hbc' := sub_pos.mpr hbc
  have h01 : A.val 0 1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (b - a) * (A.val 0 1)^2 = 0 by
      linarith only [hzero, mul_nonneg hac'.le (sq_nonneg (A.val 0 2)),
        mul_nonneg hac'.le (sq_nonneg (A.val 2 0)), mul_nonneg hbc'.le (sq_nonneg (A.val 2 1)),
        mul_nonneg hab'.le (sq_nonneg (A.val 0 1))])).resolve_left hab'.ne')
  have h02 : A.val 0 2 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (c - a) * (A.val 0 2)^2 = 0 by
      linarith only [hzero, mul_nonneg hab'.le (sq_nonneg (A.val 0 1)),
        mul_nonneg hac'.le (sq_nonneg (A.val 2 0)), mul_nonneg hbc'.le (sq_nonneg (A.val 2 1)),
        mul_nonneg hac'.le (sq_nonneg (A.val 0 2))])).resolve_left hac'.ne')
  have h20 : A.val 2 0 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (c - a) * (A.val 2 0)^2 = 0 by
      linarith only [hzero, mul_nonneg hab'.le (sq_nonneg (A.val 0 1)),
        mul_nonneg hac'.le (sq_nonneg (A.val 0 2)), mul_nonneg hbc'.le (sq_nonneg (A.val 2 1)),
        mul_nonneg hac'.le (sq_nonneg (A.val 2 0))])).resolve_left hac'.ne')
  have h21 : A.val 2 1 = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (c - b) * (A.val 2 1)^2 = 0 by
      linarith only [hzero, mul_nonneg hab'.le (sq_nonneg (A.val 0 1)),
        mul_nonneg hac'.le (sq_nonneg (A.val 0 2)), mul_nonneg hac'.le (sq_nonneg (A.val 2 0)),
        mul_nonneg hbc'.le (sq_nonneg (A.val 2 1))])).resolve_left hbc'.ne')
  have h00 : (A.val 0 0)^2 = 1 := by
    simpa only [h01, h02, zero_pow two_ne_zero, add_zero] using saddleRowSquareSum A 0
  have h22 : (A.val 2 2)^2 = 1 := by
    simpa only [h20, h21, zero_pow two_ne_zero, zero_add] using saddleRowSquareSum A 2
  obtain ⟨hOrth, hDet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp A.property
  have hRows := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hOrth
  have h10 : A.val 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hRows
    have hMul : A.val 0 0 * A.val 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h01, h02] using h
    exact (mul_eq_zero.mp hMul).resolve_left (by intro hz; simp [hz] at h00)
  have h12 : A.val 1 2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) hRows
    have hMul : A.val 2 2 * A.val 1 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, h20, h21] using h
    exact (mul_eq_zero.mp hMul).resolve_left (by intro hz; simp [hz] at h22)
  have hProd : A.val 0 0 * A.val 1 1 * A.val 2 2 = 1 := by
    simpa [Matrix.det_fin_three, h01, h02, h10, h12, h20, h21] using hDet
  have hDiag (x y z : ℝ) (hx : A.val 0 0 = x) (hy : A.val 1 1 = y) (hz : A.val 2 2 = z) :
      A.val = Matrix.diagonal ![x, y, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hx, hy, hz, h01, h02, h10, h12, h20, h21]
  rcases sq_eq_one_iff.mp h00 with hx | hx <;> rcases sq_eq_one_iff.mp h22 with hz | hz
  · left
    have hy : A.val 1 1 = 1 := by simpa [hx, hz] using hProd
    exact Subtype.ext ((hDiag 1 1 1 hx hy hz).trans (by
      change Matrix.diagonal ![(1 : ℝ), 1, 1] = 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp))
  · right; right; left
    have hy : A.val 1 1 = -1 := by rw [hx, hz] at hProd; linarith only [hProd]
    exact Subtype.ext ((hDiag 1 (-1) (-1) hx hy hz).trans saddleHalfTurn12_val.symm)
  · right; left
    have hy : A.val 1 1 = -1 := by rw [hx, hz] at hProd; linarith only [hProd]
    exact Subtype.ext ((hDiag (-1) (-1) 1 hx hy hz).trans saddleHalfTurn01_val.symm)
  · right; right; right
    have hy : A.val 1 1 = 1 := by rw [hx, hz] at hProd; linarith only [hProd]
    exact Subtype.ext ((hDiag (-1) 1 (-1) hx hy hz).trans saddleHalfTurnProduct_val.symm)

/-- The opposite-order energy is a lower bound on the whole saddle orbit. -/
theorem saddleQuadrupoleEnergy_lower {g a b c : ℝ} (hg : 0 ≤ g) (hab : a ≤ b) (hbc : b ≤ c)
    (A : SpatialSO3) : g * (a - c) ≤ saddleQuadrupoleEnergy g a b c A := by
  apply sub_nonneg.mp
  rw [saddleQuadrupoleEnergy_sub_minimum]
  have h₁ := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg (A.val 0 1))
  have h₂ := mul_nonneg (sub_nonneg.mpr (hab.trans hbc)) (sq_nonneg (A.val 0 2))
  have h₃ := mul_nonneg (sub_nonneg.mpr (hab.trans hbc)) (sq_nonneg (A.val 2 0))
  have h₄ := mul_nonneg (sub_nonneg.mpr hbc) (sq_nonneg (A.val 2 1))
  exact mul_nonneg hg (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄)

/-- The distinct-eigenvalue saddle fibre is path connected once every local
minimum of its trace interaction is global. -/
theorem isPathConnected_saddleQuadrupoleFibre_of_localMin {g a b c : ℝ}
    (hg : 0 < g) (hab : a < b) (hbc : b < c)
    (hLocalGlobal : ∀ A, IsLocalMin (saddleQuadrupoleEnergy g a b c) A →
      ∀ B, saddleQuadrupoleEnergy g a b c A ≤ saddleQuadrupoleEnergy g a b c B) :
    IsPathConnected {A | saddleQuadrupoleEnergy g a b c A < 0} := by
  let S : Set SpatialSO3 := {A | saddleQuadrupoleEnergy g a b c A < 0}
  have hContinuous : Continuous (saddleQuadrupoleEnergy g a b c) := by
    rw [saddleQuadrupoleEnergy_eq_traceOrbit]
    exact continuous_traceOrbit _ _
  have hNegOne : (1 : SpatialSO3) ∈ S := (joinedIn_saddleHalfTurn01 hg hab.le hbc).source_mem
  have hJoin (A : SpatialSO3) (hA : A ∈ S) : JoinedIn S 1 A := by
    obtain ⟨M, hAM, hMin⟩ := negativeFibre_has_joined_minimum hContinuous hA
    have hValue : saddleQuadrupoleEnergy g a b c M = g * (a - c) := by
      refine le_antisymm ?_ (saddleQuadrupoleEnergy_lower hg.le hab.le hbc.le M)
      rw [← saddleQuadrupoleEnergy_one g a b c]
      exact hLocalGlobal M hMin 1
    have hOneM : JoinedIn S 1 M := by
      rcases eq_signFrame_of_saddleQuadrupoleEnergy_minimum hg hab hbc hValue with rfl | rfl | rfl | rfl
      · exact JoinedIn.refl hNegOne
      · exact joinedIn_saddleHalfTurn01 hg hab.le hbc
      · exact joinedIn_saddleHalfTurn12 hg hab hbc.le
      · exact joinedIn_saddleHalfTurnProduct hg hab hbc
    exact hOneM.trans hAM.symm
  exact isPathConnected_iff.mpr ⟨⟨1, hNegOne⟩, fun A hA B hB => (hJoin A hA).symm.trans (hJoin B hB)⟩

end Isomerization.SpatialSO3
