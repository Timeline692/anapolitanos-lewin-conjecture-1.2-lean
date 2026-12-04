import Isomerization.TraceOrbitCritical
import Mathlib.Tactic.NoncommRing

open Filter Set
open scoped Matrix BigOperators Topology

noncomputable section
namespace Isomerization.SpatialSO3

set_option maxHeartbeats 1200000 in
/-- The change in a diagonal trace pairing under a single plane rotation. -/
theorem traceOrbit_diagonal_planeRotation (b d : Fin 3 → ℝ) (i j : Fin 3)
    (hij : i ≠ j) (t : ℝ) :
    traceOrbit (Matrix.diagonal b) (Matrix.diagonal d) (planeRotation i j hij t) =
      Matrix.trace (Matrix.diagonal b * Matrix.diagonal d) +
        (b i - b j) * (d j - d i) * Real.sin t ^ 2 := by
  have hCos : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq t]
  fin_cases i <;> fin_cases j <;>
    simp [traceOrbit, planeRotation_val, planeMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply] at hij ⊢ <;> ring_nf <;> rw [hCos] <;> ring

private theorem transpose_mul_self_val (W : SpatialSO3) : W.valᵀ * W.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp W.property).1

theorem traceOrbit_mul (B Q : Matrix (Fin 3) (Fin 3) ℝ) (U V : SpatialSO3) :
    traceOrbit B Q (U * V) = traceOrbit B (V.val * Q * V.valᵀ) U := by
  unfold traceOrbit
  change Matrix.trace (B * ((U.val * V.val) * Q * (U.val * V.val)ᵀ)) = _
  simp only [Matrix.transpose_mul, mul_assoc]

theorem traceOrbit_conj (W U : SpatialSO3) (A D : Matrix (Fin 3) (Fin 3) ℝ) :
    traceOrbit (W.val * A * W.valᵀ) (W.val * D * W.valᵀ) (W * U * W⁻¹) =
      traceOrbit A D U := by
  let w := W.val
  let u := U.val
  have hW : wᵀ * w = 1 := transpose_mul_self_val W
  have hRotate :
      (w * u * wᵀ) * (w * D * wᵀ) * (w * u * wᵀ)ᵀ =
        w * (u * D * uᵀ) * wᵀ := by
    calc
      _ = w * (u * (wᵀ * w) * D * (wᵀ * w) * uᵀ) * wᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        noncomm_ring
      _ = _ := by rw [hW, mul_one, mul_one]
  change Matrix.trace ((w * A * wᵀ) * ((w * u * wᵀ) * (w * D * wᵀ) * (w * u * wᵀ)ᵀ)) =
    Matrix.trace (A * (u * D * uᵀ))
  rw [hRotate]
  calc
    _ = Matrix.trace (w * (A * (wᵀ * w) * (u * D * uᵀ)) * wᵀ) := by
      congr 1
      noncomm_ring
    _ = _ := by rw [hW, mul_one, Matrix.trace_mul_comm, ← mul_assoc, hW, one_mul]

/-- At a local minimum, two simultaneously diagonalized eigenvalue lists
are oppositely paired, allowing ties in either list. -/
theorem paired_opposite_of_isLocalMin_traceOrbit (B Q : Matrix (Fin 3) (Fin 3) ℝ)
    (V W : SpatialSO3) (b d : Fin 3 → ℝ)
    (hB : B = W.val * Matrix.diagonal b * W.valᵀ)
    (hD : V.val * Q * V.valᵀ = W.val * Matrix.diagonal d * W.valᵀ)
    (hMin : IsLocalMin (traceOrbit B Q) V) :
    ∀ i j, (b i - b j) * (d i - d j) ≤ 0 := by
  intro i j
  by_cases hij : i = j
  · simp [hij]
  · let R := planeRotation i j hij
    let T (t : ℝ) := W * R t * W⁻¹ * V
    have hR : Continuous R := continuous_planeRotation i j hij
    have hT : Continuous T := by
      have h₁ : Continuous (fun t : ℝ => W * R t) := continuous_multiplication.comp (continuous_const.prodMk hR)
      have h₂ : Continuous (fun t : ℝ => W * R t * W⁻¹) :=
        continuous_multiplication.comp (h₁.prodMk continuous_const)
      exact continuous_multiplication.comp (h₂.prodMk continuous_const)
    have hOrigin : IsLocalMin (traceOrbit B Q) (T 0) := by simpa [T, R] using hMin
    let F := traceOrbit (Matrix.diagonal b) (Matrix.diagonal d)
    have hValue (t : ℝ) : traceOrbit B Q (T t) = F (R t) := by
      unfold T
      rw [traceOrbit_mul, hB, hD]
      exact traceOrbit_conj W (R t) _ _
    have hLocal : IsLocalMin (fun t => F (R t)) 0 :=
      (hOrigin.comp_continuous hT.continuousAt).congr
        (Filter.Eventually.of_forall fun t => hValue t)
    obtain ⟨ε, hε, hNear⟩ := Metric.eventually_nhds_iff.mp hLocal
    let t : ℝ := min ε Real.pi / 2
    have hp : 0 < t := half_pos (lt_min hε Real.pi_pos)
    have htε : t < ε := by dsimp [t]; linarith only [min_le_left ε Real.pi, hε]
    have htπ : t < Real.pi := by dsimp [t]; linarith only [min_le_right ε Real.pi, Real.pi_pos]
    have hSin : 0 < Real.sin t ^ 2 := sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hp htπ)
    have hNow : F (R 0) ≤ F (R t) := hNear (by rwa [Real.dist_eq, sub_zero, abs_of_pos hp])
    have hZero := traceOrbit_diagonal_planeRotation b d i j hij 0
    rw [Real.sin_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hZero
    change traceOrbit (Matrix.diagonal b) (Matrix.diagonal d) (planeRotation i j hij 0) ≤
      traceOrbit (Matrix.diagonal b) (Matrix.diagonal d) (planeRotation i j hij t) at hNow
    rw [hZero, traceOrbit_diagonal_planeRotation] at hNow
    have hProd : 0 ≤ (b i - b j) * (d j - d i) * Real.sin t ^ 2 := by linarith only [hNow]
    have hSign := nonneg_of_mul_nonneg_left hProd hSin
    linarith only [show (b i - b j) * (d i - d j) = -((b i - b j) * (d j - d i)) by ring, hSign]

/-- Transport the trace pairing by independent proper changes of eigenbasis. -/
theorem traceOrbit_changeFrames (A D : Matrix (Fin 3) (Fin 3) ℝ) (W Z V : SpatialSO3) :
    traceOrbit (W.val * A * W.valᵀ) (Z.val * D * Z.valᵀ) (W * V * Z⁻¹) = traceOrbit A D V := by
  calc
    _ = traceOrbit (W.val * A * W.valᵀ) D ((W * V * Z⁻¹) * Z) :=
      (traceOrbit_mul _ _ _ _).symm
    _ = traceOrbit (W.val * A * W.valᵀ) D ((W * V * W⁻¹) * W) := by simp [mul_assoc]
    _ = traceOrbit (W.val * A * W.valᵀ) (W.val * D * W.valᵀ) (W * V * W⁻¹) :=
      traceOrbit_mul _ _ _ _
    _ = _ := traceOrbit_conj W V A D

/-- Connectedness of the strict negative fibre is invariant under the two
labelled changes from reference frames to the chosen eigenbases. -/
theorem isPathConnected_traceOrbit_changeFrames (A D : Matrix (Fin 3) (Fin 3) ℝ)
    (W Z : SpatialSO3) (h : IsPathConnected {V | traceOrbit A D V < 0}) :
    IsPathConnected {V | traceOrbit (W.val * A * W.valᵀ) (Z.val * D * Z.valᵀ) V < 0} := by
  let t (V : SpatialSO3) := W * V * Z⁻¹
  have hFirst : Continuous (fun V : SpatialSO3 => W * V) :=
    continuous_multiplication.comp (continuous_const.prodMk continuous_id)
  have hCont : Continuous t :=
    continuous_multiplication.comp (hFirst.prodMk continuous_const)
  have hEq : t '' {V | traceOrbit A D V < 0} =
      {V | traceOrbit (W.val * A * W.valᵀ) (Z.val * D * Z.valᵀ) V < 0} := by
    ext V
    constructor
    · rintro ⟨X, hX, rfl⟩
      change traceOrbit (W.val * A * W.valᵀ) (Z.val * D * Z.valᵀ) (W * X * Z⁻¹) < 0
      rw [traceOrbit_changeFrames]
      exact hX
    · intro hV
      let X := W⁻¹ * V * Z
      have hx : t X = V := by simp [t, X, mul_assoc, ← mul_assoc W W⁻¹ V]
      refine ⟨X, ?_, hx⟩
      change traceOrbit A D X < 0
      rw [← traceOrbit_changeFrames A D W Z X, show W * X * Z⁻¹ = V from hx]
      exact hV
  exact hEq ▸ h.image hCont

end Isomerization.SpatialSO3
