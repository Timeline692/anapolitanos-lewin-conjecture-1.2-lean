import Isomerization.SpatialSO3Topology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace

open Filter Set
open scoped Matrix BigOperators Topology

noncomputable section
namespace Isomerization.SpatialSO3

/-- The rotation of the ordered coordinate plane (i,j), fixing its orthogonal axis. -/
def planeMatrix (i j : Fin 3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b =>
    if a = b then if a = i ∨ a = j then Real.cos t else 1
    else if a = j ∧ b = i then Real.sin t
    else if a = i ∧ b = j then -Real.sin t else 0

set_option maxHeartbeats 750000 in
theorem planeMatrix_mem (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    planeMatrix i j t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hs := Real.sin_sq_add_cos_sq t
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [planeMatrix, Matrix.mul_apply, Fin.sum_univ_three] at hij ⊢ <;>
      nlinarith only [hs]
  · rw [Matrix.det_fin_three]
    fin_cases i <;> fin_cases j <;> simp [planeMatrix] at hij ⊢ <;> nlinarith only [hs]

def planeRotation (i j : Fin 3) (hij : i ≠ j) (t : ℝ) : SpatialSO3 :=
  ⟨planeMatrix i j t, planeMatrix_mem i j hij t⟩

theorem planeRotation_val (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    (planeRotation i j hij t).val = planeMatrix i j t := rfl

theorem continuous_planeMatrix (i j : Fin 3) : Continuous (planeMatrix i j) := by
  apply continuous_pi fun a => continuous_pi fun b => ?_
  unfold planeMatrix
  split_ifs
  · exact Real.continuous_cos
  · exact continuous_const
  · exact Real.continuous_sin
  · exact Real.continuous_sin.neg
  · exact continuous_const

theorem continuous_planeRotation (i j : Fin 3) (hij : i ≠ j) :
    Continuous (planeRotation i j hij) := (continuous_planeMatrix i j).subtype_mk _

@[simp] theorem planeMatrix_zero (i j : Fin 3) : planeMatrix i j 0 = 1 := by
  ext a b
  by_cases h : a = b <;> simp [planeMatrix, Matrix.one_apply, h]

@[simp] theorem planeRotation_zero (i j : Fin 3) (hij : i ≠ j) :
    planeRotation i j hij 0 = 1 := Subtype.ext (planeMatrix_zero i j)

/-- The infinitesimal rotation of the ordered coordinate plane (i,j). -/
def planeTangent (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.single j i 1 - Matrix.single i j 1

private theorem planeTangent_transpose (i j : Fin 3) :
    (planeTangent i j)ᵀ = -planeTangent i j := by
  simp only [planeTangent, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

private theorem hasDerivAt_planeMatrix_entry (i j : Fin 3) (hij : i ≠ j) (a b : Fin 3) :
    HasDerivAt (fun t => planeMatrix i j t a b) (planeTangent i j a b) 0 := by
  simp only [planeMatrix, planeTangent, Matrix.sub_apply, Matrix.single]
  by_cases h : a = b
  · subst b
    by_cases h' : a = i ∨ a = j
    · simpa [h', and_comm] using Real.hasDerivAt_cos (0 : ℝ)
    · simpa [h', and_comm] using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  · by_cases h₁ : a = j ∧ b = i
    · rcases h₁ with ⟨rfl, rfl⟩
      simpa [hij, hij.symm] using Real.hasDerivAt_sin (0 : ℝ)
    · by_cases h₂ : a = i ∧ b = j
      · rcases h₂ with ⟨rfl, rfl⟩
        simpa [hij, hij.symm] using (Real.hasDerivAt_sin (0 : ℝ)).neg
      · have h₁' : ¬ (j = a ∧ i = b) := fun hh => h₁ ⟨hh.1.symm, hh.2.symm⟩
        have h₂' : ¬ (i = a ∧ j = b) := fun hh => h₂ ⟨hh.1.symm, hh.2.symm⟩
        simpa [h, h₁, h₂, h₁', h₂'] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))

private theorem hasDerivAt_matrix_entry_mul
    (F G : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (A i j) 0)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (B i j) 0) (i j : Fin 3) :
    HasDerivAt (fun t => (F t * G t) i j) ((A * G 0 + F 0 * B) i j) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hF i k).mul (hG k j))
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

/-- Pair a symmetric external matrix with a quadrupole in its labelled frame. -/
def traceOrbit (B Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3) : ℝ :=
  Matrix.trace (B * (V.val * Q * V.valᵀ))

theorem continuous_traceOrbit (B Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (traceOrbit B Q) := by
  have hV : Continuous (fun V : SpatialSO3 => V.val) := continuous_subtype_val
  have hT : Continuous (fun V : SpatialSO3 => V.valᵀ) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_apply j).comp hV)
  have hP : Continuous (fun V : SpatialSO3 => B * (V.val * Q * V.valᵀ)) :=
    continuous_const.mul ((hV.mul continuous_const).mul hT)
  unfold traceOrbit Matrix.trace
  exact continuous_finset_sum Finset.univ (fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hP))

private theorem hasDerivAt_trace_planeOrbit (B D : Matrix (Fin 3) (Fin 3) ℝ)
    (i j : Fin 3) (hij : i ≠ j) :
    HasDerivAt (fun t => traceOrbit B D (planeRotation i j hij t))
      (Matrix.trace (B * (planeTangent i j * D - D * planeTangent i j))) 0 := by
  let R := planeMatrix i j
  let K := planeTangent i j
  have hR : ∀ a b, HasDerivAt (fun t => R t a b) (K a b) 0 :=
    hasDerivAt_planeMatrix_entry i j hij
  have hRT (a b : Fin 3) : HasDerivAt (fun t => (R t)ᵀ a b) (Kᵀ a b) 0 := hR b a
  have hLeft (a b : Fin 3) : HasDerivAt (fun t => (R t * D) a b) ((K * D) a b) 0 := by
    simpa using hasDerivAt_matrix_entry_mul R (fun _ => D) K 0 hR
      (fun a b => hasDerivAt_const (0 : ℝ) (D a b)) a b
  have hBoth (a b : Fin 3) :
      HasDerivAt (fun t => (R t * D * (R t)ᵀ) a b) ((K * D - D * K) a b) 0 := by
    simpa only [R, K, planeMatrix_zero, Matrix.transpose_one, mul_one, one_mul, planeTangent_transpose,
      mul_neg, sub_eq_add_neg] using
        hasDerivAt_matrix_entry_mul (fun t => R t * D) (fun t => (R t)ᵀ) (K * D) Kᵀ hLeft hRT a b
  have hProduct (a b : Fin 3) :
      HasDerivAt (fun t => (B * (R t * D * (R t)ᵀ)) a b) ((B * (K * D - D * K)) a b) 0 := by
    simpa using hasDerivAt_matrix_entry_mul (fun _ => B) (fun t => R t * D * (R t)ᵀ)
      0 (K * D - D * K) (fun a b => hasDerivAt_const (0 : ℝ) (B a b)) hBoth a b
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hProduct a a)

private theorem trace_mul_planeTangent (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    Matrix.trace (A * planeTangent i j) = A i j - A j i := by
  fin_cases i <;> fin_cases j <;>
    simp [planeTangent, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single] <;> ring

/-- A local minimum over proper rotations commutes with the external tensor.
The three coordinate plane variations suffice to test the full commutator. -/
theorem commute_of_isLocalMin_traceOrbit (B Q : Matrix (Fin 3) (Fin 3) ℝ) (V : SpatialSO3)
    (hB : Bᵀ = B) (hQ : Qᵀ = Q) (hMin : IsLocalMin (traceOrbit B Q) V) :
    Commute B (V.val * Q * V.valᵀ) := by
  let D := V.val * Q * V.valᵀ
  have hD : Dᵀ = D := by
    simp only [D, Matrix.transpose_mul, Matrix.transpose_transpose, hQ, mul_assoc]
  have hEntry (i j : Fin 3) (hij : i ≠ j) : (D * B - B * D) i j = 0 := by
    let R := planeRotation i j hij
    let K := planeTangent i j
    have hC : Continuous (fun t => R t * V) := (continuous_planeRotation i j hij).mul continuous_const
    have hMin' : IsLocalMin (fun t => traceOrbit B D (R t)) 0 := by
      have h0 : IsLocalMin (traceOrbit B Q) (R 0 * V) := by simpa [R] using hMin
      have hp := h0.comp_continuous (g := fun t => R t * V) hC.continuousAt
      convert hp using 1
      ext t
      change Matrix.trace (B * ((R t).val * D * (R t).valᵀ)) =
        Matrix.trace (B * (((R t).val * V.val) * Q * ((R t).val * V.val)ᵀ))
      simp only [D, Matrix.transpose_mul, mul_assoc]
    have hZero : Matrix.trace (B * (K * D - D * K)) = 0 :=
      hMin'.hasDerivAt_eq_zero (hasDerivAt_trace_planeOrbit B D i j hij)
    have hCyclic : Matrix.trace (B * (K * D - D * K)) =
        Matrix.trace ((D * B - B * D) * K) := by
      rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc B K D,
        Matrix.trace_mul_cycle, mul_assoc B D K]
    have hAnti : (D * B - B * D)ᵀ = -(D * B - B * D) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_mul, hD, hB, neg_sub]
    have hTranspose := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hAnti
    change (D * B - B * D) j i = -(D * B - B * D) i j at hTranspose
    rw [hCyclic, trace_mul_planeTangent, hTranspose] at hZero
    linarith only [hZero]
  show B * D = D * B
  ext i j
  by_cases h : i = j
  · subst j
    have hT : (D * B)ᵀ = B * D := by rw [Matrix.transpose_mul, hD, hB]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hT |>.symm
  · exact (sub_eq_zero.mp (hEntry i j h)).symm

end Isomerization.SpatialSO3
