import Isomerization.CapHomogeneousContinuation
import Isomerization.CapMomentKernelStep
import Isomerization.HarmonicNullConeNonvanishing

open Set MvPolynomial
open scoped BigOperators Matrix Kronecker ComplexOrder

noncomputable section
namespace Isomerization

set_option warningAsError true

open private psd_kronecker from Isomerization.CapCompressedMomentSupport in
/-- A cap-positive coefficient with zero trace pairing on a left density
annihilates its support through every component of the left pencil. -/
theorem cap_linearPencil_density_support_of_nullFactor_of_re_trace_eq_zero
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (K : Matrix (a × b) (a × b) (MvPolynomial (Fin 3) ℂ)) (k : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous k)
    (A : Fin 3 → Matrix a a ℂ) (B : (Fin 3 → ℂ) → Matrix b b ℂ)
    (c : ℂ) (hc : c ≠ 0) (hB : Continuous B) (hBne : ∃ z ∈ complexNullCone, B z ≠ 0)
    (hCone : ∀ z ∈ complexNullCone, K.map (eval z) = c • ((∑ i, z i • A i) ⊗ₖ B z))
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef)
    (hPos : ∀ e ∈ V, (K.map (eval fun i => (e.val i : ℂ))).PosSemidef)
    (hTrace : ∀ e ∈ V, ((K.map (eval fun i => (e.val i : ℂ))) * (ρ ⊗ₖ (1 : Matrix b b ℂ))).trace.re = 0) :
    ∀ i, A i * ρ = 0 := by
  have hAction := cap_homogeneous_mul_eq_zero_of_re_trace_eq_zero K k hK hV hVne
    (ρ ⊗ₖ (1 : Matrix b b ℂ)) (psd_kronecker hρ Matrix.PosSemidef.one) hPos hTrace
  apply linearMoment_kronecker_annihilates_density_range A B hB hBne ρ
  intro z hz
  have h := hAction z
  rw [hCone z hz, Matrix.smul_mul] at h
  exact (smul_eq_zero.mp h).resolve_left hc

/-- For harmonic entries, a zero dipole mean suffices to obtain the
required vanishing trace pairing. -/
theorem cap_linearPencil_density_support_of_harmonic_nullFactor
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (K : Matrix (a × b) (a × b) (MvPolynomial (Fin 3) ℂ)) (k : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous k)
    (hLap : ∀ i j, (∑ l : Fin 3, pderiv l (pderiv l (K i j))) = 0)
    (A : Fin 3 → Matrix a a ℂ) (B : (Fin 3 → ℂ) → Matrix b b ℂ)
    (c : ℂ) (hc : c ≠ 0) (hB : Continuous B) (hBne : ∃ z ∈ complexNullCone, B z ≠ 0)
    (hCone : ∀ z ∈ complexNullCone, K.map (eval z) = c • ((∑ i, z i • A i) ⊗ₖ B z))
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef)
    (hPos : ∀ e ∈ V, (K.map (eval fun i => (e.val i : ℂ))).PosSemidef)
    (hMean : ∀ i, (A i * ρ).trace = 0) :
    ∀ i, A i * ρ = 0 := by
  let T := ρ ⊗ₖ (1 : Matrix b b ℂ)
  let P := ∑ i : a × b, ∑ j : a × b, MvPolynomial.C (T j i) * K i j
  have hPHom : P.IsHomogeneous k :=
    IsHomogeneous.sum _ _ _ fun i _ =>
      IsHomogeneous.sum _ _ _ fun j _ => (hK i j).C_mul (T j i)
  have hPLap : (∑ l : Fin 3, pderiv l (pderiv l P)) = 0 := by
    simp only [P, map_sum, pderiv_C_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hLap, mul_zero, Finset.sum_const_zero]
  have hEval (z : Fin 3 → ℂ) : P.eval z = (K.map (eval z) * T).trace := by
    simp only [P, map_sum, map_mul, eval_C, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.map_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hConeTrace (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) : P.eval z = 0 := by
    have hA : ((∑ i, z i • A i) * ρ).trace = 0 := by
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, hMean,
        smul_zero, Finset.sum_const_zero]
    rw [hEval, hCone z hz, Matrix.smul_mul, Matrix.trace_smul]
    change c • (((∑ i, z i • A i) ⊗ₖ B z) * (ρ ⊗ₖ (1 : Matrix b b ℂ))).trace = 0
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hA, zero_mul, smul_zero]
  have hPZero : P = 0 := by
    by_contra hP
    obtain ⟨z, hz, hNe⟩ :=
      exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic hPHom hPLap hP
    exact hNe (hConeTrace z hz)
  apply cap_linearPencil_density_support_of_nullFactor_of_re_trace_eq_zero
    K k hK A B c hc hB hBne hCone hV hVne ρ hρ hPos
  intro e _
  change ((K.map (eval fun i => (e.val i : ℂ))) * T).trace.re = 0
  rw [← hEval, hPZero, map_zero, Complex.zero_re]

end Isomerization
