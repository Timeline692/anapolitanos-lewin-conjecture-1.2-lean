import Isomerization.TraceOrbitOrder
import Isomerization.SpatialSO3Compact
import Isomerization.SpatialJointDiagonalization
import Isomerization.TraceRearrangementMin
import Isomerization.NegativeFibreConnectivity

open Filter Set
open scoped Matrix BigOperators Topology

noncomputable section
namespace Isomerization.SpatialSO3

private theorem orthogonal_val (V : SpatialSO3) : V.val ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp V.property).1

private theorem val_mul_transpose (V : SpatialSO3) : V.val * V.valᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (orthogonal_val V)

private theorem val_transpose_mul (V : SpatialSO3) : V.valᵀ * V.val = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (orthogonal_val V)

theorem transpose_orbit (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ = Q) (V : SpatialSO3) :
    (V.val * Q * V.valᵀ)ᵀ = V.val * Q * V.valᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, mul_assoc]

theorem orbit_eq_zero_iff (Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3) :
    V.val * Q * V.valᵀ = 0 ↔ Q = 0 := by
  constructor
  · intro h
    calc
      Q = (V.valᵀ * V.val) * Q * (V.valᵀ * V.val) := by rw [val_transpose_mul, one_mul, mul_one]
      _ = V.valᵀ * (V.val * Q * V.valᵀ) * V.val := by noncomm_ring
      _ = 0 := by rw [h, mul_zero, zero_mul]
  · rintro rfl
    rw [mul_zero, zero_mul]

theorem trace_orbit_tensor (Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3) :
    Matrix.trace (V.val * Q * V.valᵀ) = Matrix.trace Q := by
  rw [Matrix.trace_mul_cycle, val_transpose_mul, one_mul]

/-- Every local minimum of the symmetric tensor trace pairing over proper
rotations is a global minimum. -/
theorem traceOrbit_le_of_isLocalMin (B Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3)
    (hB : Bᵀ = B) (hQ : Qᵀ = Q) (hMin : IsLocalMin (traceOrbit B Q) V) :
    ∀ V' : SpatialSO3, traceOrbit B Q V ≤ traceOrbit B Q V' := by
  let D := V.val * Q * V.valᵀ
  have hComm := commute_of_isLocalMin_traceOrbit B Q V hB hQ hMin
  obtain ⟨W, b, d, hb, hd⟩ := exists_proper_jointDiagonalization B D hB (transpose_orbit Q hQ V) hComm
  have hOpp := paired_opposite_of_isLocalMin_traceOrbit B Q V W b d hb hd hMin
  intro V'
  let U := V' * V⁻¹
  have hRotate : U.val * D * U.valᵀ = V'.val * Q * V'.valᵀ := by
    change (V'.val * V.valᵀ) * (V.val * Q * V.valᵀ) * (V'.val * V.valᵀ)ᵀ = _
    calc
      _ = V'.val * ((V.valᵀ * V.val) * Q * (V.valᵀ * V.val)) * V'.valᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        noncomm_ring
      _ = _ := by rw [val_transpose_mul, one_mul, mul_one]
  have h := traceOrbit_min_of_paired_opposite B D W.val b d (val_mul_transpose W)
    (val_transpose_mul W) hb hd hOpp U.val (val_mul_transpose U) (val_transpose_mul U)
  exact h.trans_eq (congrArg (fun M => Matrix.trace (B * M)) hRotate)

/-- A local minimum of the trace pairing of two nonzero traceless symmetric
tensors is strictly negative, including repeated eigenvalues. -/
theorem traceOrbit_neg_of_isLocalMin (B Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3)
    (hB : Bᵀ = B) (hQ : Qᵀ = Q) (hBt : Matrix.trace B = 0) (hQt : Matrix.trace Q = 0)
    (hBn : B ≠ 0) (hQn : Q ≠ 0) (hMin : IsLocalMin (traceOrbit B Q) V) :
    traceOrbit B Q V < 0 := by
  let D := V.val * Q * V.valᵀ
  have hComm := commute_of_isLocalMin_traceOrbit B Q V hB hQ hMin
  obtain ⟨W, b, d, hb, hd⟩ := exists_proper_jointDiagonalization B D hB (transpose_orbit Q hQ V) hComm
  have hOpp := paired_opposite_of_isLocalMin_traceOrbit B Q V W b d hb hd hMin
  have hDt : Matrix.trace D = 0 := (trace_orbit_tensor Q V).trans hQt
  have hDn : D ≠ 0 := fun h => hQn ((orbit_eq_zero_iff Q V).mp h)
  exact trace_mul_lt_zero_of_traceless_paired_opposite B D W.val b d (val_transpose_mul W)
    hb hd hOpp hBt hDt hBn hDn

theorem exists_traceOrbit_neg (B Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : Bᵀ = B) (hQ : Qᵀ = Q) (hBt : Matrix.trace B = 0) (hQt : Matrix.trace Q = 0)
    (hBn : B ≠ 0) (hQn : Q ≠ 0) : ∃ V : SpatialSO3, traceOrbit B Q V < 0 := by
  obtain ⟨V, _, hMin⟩ := isCompact_univ.exists_isMinOn
    ⟨(1 : SpatialSO3), mem_univ _⟩ (continuous_traceOrbit B Q).continuousOn
  have hLocal : IsLocalMin (traceOrbit B Q) V := .of_forall fun U => hMin (mem_univ U)
  exact ⟨V, traceOrbit_neg_of_isLocalMin B Q V hB hQ hBt hQt hBn hQn hLocal⟩

/-- Reduction of the quadrupole connectivity theorem to the active base and
one connected negative fibre. The local-to-global analysis and strict
negativity of every active fibre follow from the trace pairing itself. -/
theorem isPathConnected_quadrupole_traceRegion_of_fibre
    (B : SpatialSO3 → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hCont : Continuous B) (hB : ∀ U, (B U)ᵀ = B U) (hBt : ∀ U, Matrix.trace (B U) = 0)
    (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (hBase : IsPreconnected {U | B U ≠ 0}) (U₀ : SpatialSO3) (hU₀ : B U₀ ≠ 0)
    (hFibre : IsPathConnected {V | traceOrbit (B U₀) Q V < 0}) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 | traceOrbit (B p.1) Q p.2 < 0} := by
  let F (p : SpatialSO3 × SpatialSO3) := traceOrbit (B p.1) Q p.2
  let A := {U | B U ≠ 0}
  have hOpen : IsOpen A := isOpen_ne_fun hCont continuous_const
  have hF : Continuous F := by
    have hV : Continuous (fun p : SpatialSO3 × SpatialSO3 => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hMat : Continuous (fun p : SpatialSO3 × SpatialSO3 => B p.1 * (p.2.val * Q * p.2.valᵀ)) :=
      (hCont.comp continuous_fst).mul ((hV.mul continuous_const).mul hV.matrix_transpose)
    unfold F traceOrbit Matrix.trace
    exact continuous_finset_sum Finset.univ (fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp hMat))
  refine isPathConnected_negativeRegion_of_fibre_minima_on_openBase hF hOpen hBase ?_ ?_ ?_
    ⟨U₀, hU₀⟩ hFibre
  · intro U hNeg hZero
    change traceOrbit (B U.1) Q U.2 < 0 at hNeg
    change B U.1 = 0 at hZero
    simp [traceOrbit, hZero] at hNeg
  · intro U hU
    exact exists_traceOrbit_neg (B U) Q (hB U) hQ (hBt U) hQt hU hQn
  · intro U _ V hMin
    exact traceOrbit_le_of_isLocalMin (B U) Q V (hB U) hQ hMin

end Isomerization.SpatialSO3
