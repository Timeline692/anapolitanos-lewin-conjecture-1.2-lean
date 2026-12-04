import Isomerization.TraceOrbitCritical

open scoped Matrix BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

private def axisSquared (u : Fin 3 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

private def axisProjector (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => u i * u j

private def axisSkew (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]

private def rodriguesMatrix (u : Fin 3 → ℝ) (c s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  c • 1 + (1 - c) • axisProjector u + s • axisSkew u

set_option maxHeartbeats 1800000 in
private theorem rodriguesMatrix_orthogonality (u : Fin 3 → ℝ) (c s : ℝ) :
    rodriguesMatrix u c s * (rodriguesMatrix u c s)ᵀ =
      (c ^ 2 + s ^ 2 * axisSquared u) • 1 +
        (2 * c * (1 - c) + (1 - c) ^ 2 * axisSquared u - s ^ 2) • axisProjector u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rodriguesMatrix, axisProjector, axisSkew, axisSquared, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.one_apply] <;> ring

set_option maxHeartbeats 1200000 in
private theorem rodriguesMatrix_det (u : Fin 3 → ℝ) (c s : ℝ) :
    (rodriguesMatrix u c s).det =
      (c + (1 - c) * axisSquared u) * (c ^ 2 + s ^ 2 * axisSquared u) := by
  rw [Matrix.det_fin_three]
  simp [rodriguesMatrix, axisProjector, axisSkew, axisSquared]
  ring

/-- The proper rotation parametrized by a unit axis and its angle. -/
def aboutAxis (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (t : ℝ) : SpatialSO3 := by
  let c := Real.cos t
  let s := Real.sin t
  have hUnit : axisSquared u = 1 := hu
  have hCircle : c ^ 2 + s ^ 2 = 1 := by
    rw [add_comm]
    exact Real.sin_sq_add_cos_sq t
  refine ⟨rodriguesMatrix u c s, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
    rw [rodriguesMatrix_orthogonality, hUnit, mul_one, mul_one, hCircle, one_smul]
    have hCoeff : 2 * c * (1 - c) + (1 - c) ^ 2 - s ^ 2 = 0 := by
      linear_combination -hCircle
    rw [hCoeff, zero_smul, add_zero]
  · rw [rodriguesMatrix_det, hUnit, mul_one, mul_one, hCircle, mul_one]
    ring

@[simp] theorem aboutAxis_zero (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    aboutAxis u hu 0 = 1 := by
  apply Subtype.ext
  change rodriguesMatrix u (Real.cos 0) (Real.sin 0) = 1
  simp [rodriguesMatrix]

theorem continuous_aboutAxis (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    Continuous (aboutAxis u hu) := by
  apply Continuous.subtype_mk
  apply continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun t => rodriguesMatrix u (Real.cos t) (Real.sin t) i j)
  simp only [rodriguesMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem analyticAt_aboutAxis_entry (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (i j : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun r => (aboutAxis u hu r).val i j) t := by
  change AnalyticAt ℝ (fun r => rodriguesMatrix u (Real.cos r) (Real.sin r) i j) t
  simp only [rodriguesMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Real.analyticAt_cos.mul analyticAt_const).add
    ((analyticAt_const.sub Real.analyticAt_cos).mul analyticAt_const)).add
    (Real.analyticAt_sin.mul analyticAt_const)

private def axisEvenConj (P K Q : Matrix (Fin 3) (Fin 3) ℝ) (c s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let D := c • 1 + (1 - c) • P
  D * Q * Dᵀ + s ^ 2 • (K * Q * Kᵀ)

private theorem rodriguesMatrix_conj_pair (u : Fin 3 → ℝ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (c s : ℝ) :
    rodriguesMatrix u c s * Q * (rodriguesMatrix u c s)ᵀ +
      rodriguesMatrix u c (-s) * Q * (rodriguesMatrix u c (-s))ᵀ =
      (2 : ℝ) • axisEvenConj (axisProjector u) (axisSkew u) Q c s := by
  ext i j
  simp only [rodriguesMatrix, axisEvenConj, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private def coordinateLine (i j : Fin 3) : ℝ := if i = j then 1 else 0

private def diagonalSigns (i : Fin 4) (j : Fin 3) : ℝ :=
  if j = 0 then 1
  else if j = 1 then if i = 0 ∨ i = 1 then 1 else -1
  else if i = 0 ∨ i = 2 then 1 else -1

private def diagonalLine (i : Fin 4) (j : Fin 3) : ℝ :=
  Real.sqrt (1 / 3) * diagonalSigns i j

private theorem coordinateLine_unit (i : Fin 3) :
    coordinateLine i 0 ^ 2 + coordinateLine i 1 ^ 2 + coordinateLine i 2 ^ 2 = 1 := by
  fin_cases i <;> norm_num [coordinateLine, Fin.ext_iff]

private theorem diagonalLine_unit (i : Fin 4) :
    diagonalLine i 0 ^ 2 + diagonalLine i 1 ^ 2 + diagonalLine i 2 ^ 2 = 1 := by
  have h : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [diagonalLine, diagonalSigns, Fin.ext_iff, mul_pow, h]

private theorem diagonalLine_projector (i : Fin 4) :
    axisProjector (diagonalLine i) = (1 / 3 : ℝ) • axisProjector (diagonalSigns i) := by
  have h : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  ext j k
  simp only [axisProjector, diagonalLine, Matrix.smul_apply, smul_eq_mul]
  linear_combination diagonalSigns i j * diagonalSigns i k * h

private theorem diagonalLine_skew (i : Fin 4) :
    axisSkew (diagonalLine i) = Real.sqrt (1 / 3) • axisSkew (diagonalSigns i) := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [axisSkew, diagonalLine]

private theorem axisEvenConj_diagonal (i : Fin 4)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (c s : ℝ) :
    axisEvenConj (axisProjector (diagonalLine i)) (axisSkew (diagonalLine i)) Q c s =
      let D := c • 1 + ((1 - c) / 3) • axisProjector (diagonalSigns i)
      D * Q * Dᵀ + (s ^ 2 / 3) • (axisSkew (diagonalSigns i) * Q * (axisSkew (diagonalSigns i))ᵀ) := by
  have h : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  simp only [axisEvenConj, diagonalLine_projector, diagonalLine_skew, smul_smul,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h]
  rw [show (1 - c) * (1 / 3) = (1 - c) / 3 by ring,
    show s ^ 2 * (1 / 3) = s ^ 2 / 3 by ring]

private theorem sum_fin_four {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  abel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3500 in
private theorem axisEvenConj_weighted_average
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (hTrace : Matrix.trace Q = 0) (c s : ℝ) :
    (2 / 15 : ℝ) • (∑ i : Fin 3,
      axisEvenConj (axisProjector (coordinateLine i)) (axisSkew (coordinateLine i)) Q c s) +
    (3 / 20 : ℝ) • (∑ i : Fin 4,
      axisEvenConj (axisProjector (diagonalLine i)) (axisSkew (diagonalLine i)) Q c s) =
      (c ^ 2 + (2 / 3) * c * (1 - c) + (2 / 15) * (1 - c) ^ 2 - s ^ 2 / 3) • Q := by
  have h10 : Q 1 0 = Q 0 1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hQ
  have h20 : Q 2 0 = Q 0 2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hQ
  have h21 : Q 2 1 = Q 1 2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hQ
  have h22 : Q 2 2 = -Q 0 0 - Q 1 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at hTrace
    linarith only [hTrace]
  ext i j
  simp_rw [axisEvenConj_diagonal]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    sum_fin_four, Fin.sum_univ_three, axisEvenConj, Matrix.mul_apply, Matrix.transpose_apply]
  have exhaustive (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases exhaustive i with rfl | rfl | rfl <;>
    rcases exhaustive j with rfl | rfl | rfl <;>
    norm_num [axisProjector, axisSkew, coordinateLine, diagonalSigns, Fin.ext_iff,
      Matrix.one_apply, Matrix.cons_val_two, h10, h20, h21, h22] <;> ring

/-- The three coordinate lines and four body diagonals, each used with both
signs of the angle, supply an exact fourth-moment average on the sphere. -/
def quadrupoleAverageRotation (k : (Fin 3 ⊕ Fin 4) × Bool) (t : ℝ) : SpatialSO3 :=
  let a := if k.2 then t else -t
  match k.1 with
  | Sum.inl i => aboutAxis (coordinateLine i) (coordinateLine_unit i) a
  | Sum.inr i => aboutAxis (diagonalLine i) (diagonalLine_unit i) a

def quadrupoleAverageWeight (k : (Fin 3 ⊕ Fin 4) × Bool) : ℝ :=
  match k.1 with
  | Sum.inl _ => 1 / 15
  | Sum.inr _ => 3 / 40

theorem quadrupoleAverageWeight_pos (k : (Fin 3 ⊕ Fin 4) × Bool) :
    0 < quadrupoleAverageWeight k := by
  rcases k with ⟨k, b⟩
  cases k <;> norm_num [quadrupoleAverageWeight]

theorem continuous_quadrupoleAverageRotation (k : (Fin 3 ⊕ Fin 4) × Bool) :
    Continuous (quadrupoleAverageRotation k) := by
  rcases k with ⟨k, b⟩
  change Continuous (fun t => quadrupoleAverageRotation (k, b) t)
  cases k with
  | inl i =>
    cases b
    · exact (continuous_aboutAxis _ (coordinateLine_unit i)).comp continuous_neg
    · exact continuous_aboutAxis _ (coordinateLine_unit i)
  | inr i =>
    cases b
    · exact (continuous_aboutAxis _ (diagonalLine_unit i)).comp continuous_neg
    · exact continuous_aboutAxis _ (diagonalLine_unit i)

@[simp] theorem quadrupoleAverageRotation_zero (k : (Fin 3 ⊕ Fin 4) × Bool) :
    quadrupoleAverageRotation k 0 = 1 := by
  rcases k with ⟨k, b⟩
  cases k <;> cases b <;> simp [quadrupoleAverageRotation]

theorem analyticAt_quadrupoleAverageRotation_entry (k : (Fin 3 ⊕ Fin 4) × Bool)
    (i j : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun r => (quadrupoleAverageRotation k r).val i j) t := by
  rcases k with ⟨k, b⟩
  cases k <;> cases b <;> simp only [quadrupoleAverageRotation, Bool.false_eq_true, if_false, if_true]
  · exact (analyticAt_aboutAxis_entry _ _ i j (-t)).comp analyticAt_id.neg
  · exact analyticAt_aboutAxis_entry _ _ i j t
  · exact (analyticAt_aboutAxis_entry _ _ i j (-t)).comp analyticAt_id.neg
  · exact analyticAt_aboutAxis_entry _ _ i j t

/-- The average includes the ordinary rotation about the third coordinate axis. -/
theorem quadrupoleAverageRotation_third (t : ℝ) :
    quadrupoleAverageRotation (Sum.inl 2, true) t = planeRotation 0 1 (by decide) t := by
  apply Subtype.ext
  change rodriguesMatrix (coordinateLine 2) (Real.cos t) (Real.sin t) = planeMatrix 0 1 t
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rodriguesMatrix, planeMatrix, axisProjector, axisSkew, coordinateLine,
      Matrix.one_apply, Fin.ext_iff]

/-- Exact scalar average of conjugation of a symmetric tracefree quadrupole.
This uses signed coordinate and body diagonal rotations with positive weights. -/
theorem quadrupoleAverageRotation_conj (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ = Q) (hTrace : Matrix.trace Q = 0) (t : ℝ) :
    (∑ k, quadrupoleAverageWeight k •
      ((quadrupoleAverageRotation k t).val * Q * (quadrupoleAverageRotation k t).valᵀ)) =
      (Real.cos t ^ 2 + (2 / 3) * Real.cos t * (1 - Real.cos t) +
        (2 / 15) * (1 - Real.cos t) ^ 2 - Real.sin t ^ 2 / 3) • Q := by
  classical
  rw [← axisEvenConj_weighted_average Q hQ hTrace (Real.cos t) (Real.sin t)]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have pair (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
      (aboutAxis u hu (-t)).val * Q * (aboutAxis u hu (-t)).valᵀ +
        (aboutAxis u hu t).val * Q * (aboutAxis u hu t).valᵀ =
        (2 : ℝ) • axisEvenConj (axisProjector u) (axisSkew u) Q (Real.cos t) (Real.sin t) := by
    change rodriguesMatrix u (Real.cos (-t)) (Real.sin (-t)) * Q *
        (rodriguesMatrix u (Real.cos (-t)) (Real.sin (-t)))ᵀ +
      rodriguesMatrix u (Real.cos t) (Real.sin t) * Q *
        (rodriguesMatrix u (Real.cos t) (Real.sin t))ᵀ = _
    rw [Real.cos_neg, Real.sin_neg, add_comm, rodriguesMatrix_conj_pair]
  simp only [Fintype.sum_bool, quadrupoleAverageWeight, quadrupoleAverageRotation,
    Bool.false_eq_true, if_false, if_true]
  have pair' (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
      (aboutAxis u hu t).val * Q * (aboutAxis u hu t).valᵀ +
        (aboutAxis u hu (-t)).val * Q * (aboutAxis u hu (-t)).valᵀ =
        (2 : ℝ) • axisEvenConj (axisProjector u) (axisSkew u) Q (Real.cos t) (Real.sin t) :=
    (add_comm _ _).trans (pair u hu)
  simp only [← smul_add, pair', smul_smul]
  norm_num
  simp [Finset.smul_sum]

end Isomerization.SpatialSO3
