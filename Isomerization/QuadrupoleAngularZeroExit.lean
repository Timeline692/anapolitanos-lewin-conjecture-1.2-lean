import Isomerization.AnalyticAveragingExit
import Isomerization.QuadrupoleRotationAverage
import Isomerization.SpatialSO3AxisAngles

open Set Filter Topology
open scoped Matrix BigOperators Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Index" => (Fin 3 ⊕ Fin 4) × Bool

/-- Conjugation of a laboratory quadrupole by a labelled proper rotation. -/
def rotateQuadrupole (U : SpatialSO3) : M →ₗ[ℝ] M where
  toFun Q := U.val * Q * U.valᵀ
  map_add' Q R := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c Q := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

private theorem rotateQuadrupole_mul (U V : SpatialSO3) (Q : M) :
    rotateQuadrupole (U * V) Q = rotateQuadrupole U (rotateQuadrupole V Q) := by
  change (U.val * V.val) * Q * (U.val * V.val)ᵀ =
    U.val * (V.val * Q * V.valᵀ) * U.valᵀ
  simp only [Matrix.transpose_mul, mul_assoc]

private theorem rotateQuadrupole_transpose (U : SpatialSO3) (Q : M) (hQ : Qᵀ = Q) :
    (rotateQuadrupole U Q)ᵀ = rotateQuadrupole U Q := by
  change (U.val * Q * U.valᵀ)ᵀ = U.val * Q * U.valᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, mul_assoc]

private theorem rotateQuadrupole_trace (U : SpatialSO3) (Q : M) :
    Matrix.trace (rotateQuadrupole U Q) = Matrix.trace Q := by
  have hU := (Matrix.mem_specialOrthogonalGroup_iff.mp U.property).1
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hU
  change Matrix.trace (U.val * Q * U.valᵀ) = Matrix.trace Q
  rw [Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

private def averageFactor (t : ℝ) : ℝ :=
  Real.cos t ^ 2 + (2 / 3) * Real.cos t * (1 - Real.cos t) +
    (2 / 15) * (1 - Real.cos t) ^ 2 - Real.sin t ^ 2 / 3

private def averagingFrame (S U : SpatialSO3) (i : Index) (t : ℝ) : SpatialSO3 :=
  S * quadrupoleAverageRotation i t * S⁻¹ * U

private theorem averagingFrame_zero (S U : SpatialSO3) (i : Index) :
    averagingFrame S U i 0 = U := by simp [averagingFrame]

private theorem continuous_averagingFrame (S U : SpatialSO3) (i : Index) :
    Continuous (averagingFrame S U i) :=
  ((continuous_const.mul (continuous_quadrupoleAverageRotation i)).mul continuous_const).mul
    continuous_const

private theorem analyticAt_matrix_mul_entry {A B : ℝ → M} {t : ℝ}
    (hA : ∀ i j, AnalyticAt ℝ (fun s => A s i j) t)
    (hB : ∀ i j, AnalyticAt ℝ (fun s => B s i j) t) (i j : Fin 3) :
    AnalyticAt ℝ (fun s => (A s * B s) i j) t := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ (fun k _ => (hA i k).mul (hB k j))

private theorem analyticAt_averagingFrame_entry (S U : SpatialSO3) (i : Index) (c t : ℝ)
    (j k : Fin 3) : AnalyticAt ℝ (fun s => (averagingFrame S U i (c * s)).val j k) t := by
  change AnalyticAt ℝ
    (fun s => (S.val * (quadrupoleAverageRotation i (c * s)).val * (S⁻¹).val * U.val) j k) t
  refine analyticAt_matrix_mul_entry (B := fun _ => U.val)
    (fun a b => ?_) (fun _ _ => analyticAt_const) j k
  refine analyticAt_matrix_mul_entry (B := fun _ => (S⁻¹).val)
    (fun m n => ?_) (fun _ _ => analyticAt_const) a b
  exact analyticAt_matrix_mul_entry (A := fun _ => S.val) (fun _ _ => analyticAt_const)
    (fun p q => (analyticAt_quadrupoleAverageRotation_entry i p q (c * t)).comp
      (analyticAt_const.mul analyticAt_id)) m n

private theorem analyticAt_rotateQuadrupole {U : ℝ → SpatialSO3} {t : ℝ}
    (hU : ∀ i j, AnalyticAt ℝ (fun s => (U s).val i j) t) (Q : M) :
    AnalyticAt ℝ (fun s => rotateQuadrupole (U s) Q) t := by
  apply AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  change AnalyticAt ℝ (fun s => ((U s).val * Q * (U s).valᵀ) i j) t
  exact analyticAt_matrix_mul_entry (B := fun s => (U s).valᵀ)
    (fun a b => analyticAt_matrix_mul_entry (B := fun _ => Q) hU (fun _ _ => analyticAt_const) a b)
    (fun a b => hU b a) i j

private theorem rotateQuadrupole_averagingFrame (Q : M) (hQ : Qᵀ = Q)
    (hTrace : Matrix.trace Q = 0) (S U : SpatialSO3) (t : ℝ) :
    (∑ i : Index, quadrupoleAverageWeight i • rotateQuadrupole (averagingFrame S U i t) Q) =
      averageFactor t • rotateQuadrupole U Q := by
  let P := rotateQuadrupole (S⁻¹ * U) Q
  have hP : Pᵀ = P := rotateQuadrupole_transpose _ _ hQ
  have hTraceP : Matrix.trace P = 0 := (rotateQuadrupole_trace _ _).trans hTrace
  have hAvg : (∑ i : Index, quadrupoleAverageWeight i •
      rotateQuadrupole (quadrupoleAverageRotation i t) P) = averageFactor t • P :=
    quadrupoleAverageRotation_conj P hP hTraceP t
  have hMapped := congrArg (rotateQuadrupole S) hAvg
  simpa only [P, map_sum, map_smul, ← rotateQuadrupole_mul, averagingFrame, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel_left] using hMapped

/-- A joint leading quadrupole coefficient. A sum allows arbitrary joint
quadrupole tensors, including those of electronic states that are not products. -/
def jointQuadrupoleAngular {κ : Type*} [Fintype κ] (F : M →L[ℝ] M →L[ℝ] ℝ)
    (A B : κ → M) (p : SpatialSO3 × SpatialSO3) : ℝ :=
  ∑ l, F (rotateQuadrupole p.1 (A l)) (rotateQuadrupole p.2 (B l))

private theorem jointQuadrupoleAngular_average_left {κ : Type*} [Fintype κ]
    (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : κ → M)
    (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, Matrix.trace (A l) = 0)
    (S U V : SpatialSO3) (t : ℝ) :
    (∑ i : Index, quadrupoleAverageWeight i *
      jointQuadrupoleAngular F A B (averagingFrame S U i t, V)) =
      averageFactor t * jointQuadrupoleAngular F A B (U, V) := by
  simp only [jointQuadrupoleAngular, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  let L := F.flip (rotateQuadrupole V (B l))
  have h := congrArg L (rotateQuadrupole_averagingFrame (A l) (hA l) (hTraceA l) S U t)
  simpa only [map_sum, map_smul, smul_eq_mul, L, ContinuousLinearMap.flip_apply] using h

private theorem jointQuadrupoleAngular_average_right {κ : Type*} [Fintype κ]
    (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : κ → M)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, Matrix.trace (B l) = 0)
    (S U V : SpatialSO3) (t : ℝ) :
    (∑ i : Index, quadrupoleAverageWeight i *
      jointQuadrupoleAngular F A B (U, averagingFrame S V i t)) =
      averageFactor t * jointQuadrupoleAngular F A B (U, V) := by
  simp only [jointQuadrupoleAngular, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  let L := F (rotateQuadrupole U (A l))
  have h := congrArg L (rotateQuadrupole_averagingFrame (B l) (hB l) (hTraceB l) S V t)
  simpa only [map_sum, map_smul, smul_eq_mul, L] using h

/-- At every zero of a nontrivial joint quadrupole coefficient there is a
negative leading term along a continuous pair of proper-rotation paths. A
strict negative next-order margin is preserved along a short initial arc. -/
theorem exists_negativeArc_of_jointQuadrupoleAngular_zero
    {κ : Type*} [Fintype κ] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : κ → M)
    (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, Matrix.trace (A l) = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, Matrix.trace (B l) = 0)
    (x : SpatialSO3 × SpatialSO3) (margin : SpatialSO3 × SpatialSO3 → ℝ)
    (hMargin : Continuous margin) (hB₀ : margin x < 0)
    (hH₀ : jointQuadrupoleAngular F A B x = 0)
    (hNonzero : ∃ y, jointQuadrupoleAngular F A B y ≠ 0) :
    ∃ y, ∃ p : Path x y, (∀ t, jointQuadrupoleAngular F A B (p t) ≤ 0) ∧
      jointQuadrupoleAngular F A B y < 0 ∧ ∀ t, margin (p t) < 0 := by
  let H := jointQuadrupoleAngular F A B
  obtain ⟨y, hy⟩ := hNonzero
  obtain ⟨S, α, hα⟩ := exists_conj_planeRotation (y.1 * x.1⁻¹)
  obtain ⟨T, β, hβ⟩ := exists_conj_planeRotation (y.2 * x.2⁻¹)
  let γ (i : Index × Index) (s : ℝ) : SpatialSO3 × SpatialSO3 :=
    (averagingFrame S x.1 i.1 (α * s), averagingFrame T x.2 i.2 (β * s))
  let w (i : Index × Index) := quadrupoleAverageWeight i.1 * quadrupoleAverageWeight i.2
  have hw (i : Index × Index) : 0 < w i :=
    mul_pos (quadrupoleAverageWeight_pos _) (quadrupoleAverageWeight_pos _)
  have hCont (i : Index × Index) : Continuous (γ i) :=
    ((continuous_averagingFrame S x.1 i.1).comp (continuous_const.mul continuous_id)).prodMk
      ((continuous_averagingFrame T x.2 i.2).comp (continuous_const.mul continuous_id))
  have hStart (i : Index × Index) : γ i 0 = x := by simp [γ, averagingFrame_zero]
  have hAnalytic (i : Index × Index) (s : ℝ) : AnalyticAt ℝ (fun t => H (γ i t)) s := by
    unfold H jointQuadrupoleAngular
    apply Finset.analyticAt_fun_sum
    intro l _
    have hL := analyticAt_rotateQuadrupole (analyticAt_averagingFrame_entry S x.1 i.1 α s) (A l)
    have hR := analyticAt_rotateQuadrupole (analyticAt_averagingFrame_entry T x.2 i.2 β s) (B l)
    exact (F.analyticAt_bilinear _).comp (hL.prod hR)
  have hNontrivial : ∃ i : Index × Index, analyticOrderAt (fun s => H (γ i s)) 0 ≠ ⊤ := by
    let j : Index := (Sum.inl 2, true)
    refine ⟨(j, j), ?_⟩
    intro hZero
    have hAnal : AnalyticOnNhd ℝ (fun s => H (γ (j, j) s)) univ :=
      fun s _ => hAnalytic (j, j) s
    have hEq := hAnal.eq_of_eventuallyEq analyticOnNhd_const (analyticOrderAt_eq_top.mp hZero)
    have hEnd : γ (j, j) 1 = y := by
      simp [γ, j, averagingFrame, quadrupoleAverageRotation_third, hα, hβ]
    exact hy (hEnd ▸ congrFun hEq 1)
  have hMean (s : ℝ) : ∑ i, w i * H (γ i s) = 0 := by
    calc
      _ = ∑ i : Index, quadrupoleAverageWeight i * (∑ j : Index,
          quadrupoleAverageWeight j * H (γ (i, j) s)) := by
        rw [Fintype.sum_prod_type]
        simp only [w, Finset.mul_sum, mul_assoc]
      _ = ∑ i : Index, quadrupoleAverageWeight i * (averageFactor (β * s) *
          H (averagingFrame S x.1 i (α * s), x.2)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (quadrupoleAverageWeight i * ·)
          (jointQuadrupoleAngular_average_right F A B hB hTraceB
            T (averagingFrame S x.1 i (α * s)) x.2 (β * s))
      _ = averageFactor (β * s) * (∑ i : Index, quadrupoleAverageWeight i *
          H (averagingFrame S x.1 i (α * s), x.2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by
        dsimp only [H]
        rw [jointQuadrupoleAngular_average_left F A B hA hTraceA, hH₀, mul_zero, mul_zero]
  exact exists_negativeArc_of_analytic_weighted_sum_zero γ w hw hCont hStart H margin hMargin
    hH₀ hB₀ (fun i => hAnalytic i 0) hNontrivial hMean

end Isomerization.SpatialSO3
