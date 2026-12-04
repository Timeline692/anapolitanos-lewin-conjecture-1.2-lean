import Isomerization.CapPencilDensitySupport
import Isomerization.GroundComplexCoulombDirectionMatrix
import Isomerization.GroundDiagonalHarmonicPolarization

open Metric MvPolynomial Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxHeartbeats 6500000 in
/-- A positive fixed density whose trace against the physical coefficient
vanishes on the null cone has zero real trace in every physical direction. -/
theorem bodyFrameGroundComplexCoulombMatrix_trace_mul_re_eq_zero_of_nullCone
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (T : Matrix ι ι ℂ) (hT : T.PosSemidef) :
    let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k
    (∀ e ∈ complexNullCone, (K.map (eval e) * T).trace = 0) →
    ∀ e : UnitSpatialSphere, (K.map (eval fun j => (e.val j : ℂ)) * T).trace.re = 0 := by
  intro K hCone e
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT.nonneg
  change T = Cᴴ * C at hC
  let w (j i : ι) : ℂ := Cᴴ i j
  have hTrace (M : Matrix ι ι ℂ) :
      (M * T).trace = ∑ j, star (w j) ⬝ᵥ M *ᵥ w j := by
    rw [hC, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, w, Matrix.conjTranspose_apply, star_star]
  let Q (a : ι → ℂ) (z : Fin 3 → ℂ) := bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v a a z k
  have hCoeff (a : ι → ℂ) (z : Fin 3 → ℂ) :
      star a ⬝ᵥ K.map (eval z) *ᵥ a = Q a z :=
    bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V u v h₁ h₂ hNe₁ hNe₂ hu hv a a k z
  have hTraceCoeff (z : Fin 3 → ℂ) : (K.map (eval z) * T).trace = ∑ j, Q (w j) z := by
    simp only [hTrace, hCoeff]
  have hZero (z : Fin 3 → ℂ) : Q 0 z = 0 := by
    rw [← hCoeff]
    simp only [Matrix.mulVec_zero, dotProduct_zero]
  have hExpansion (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      Q 0 z = ∑ j, (1 : ℂ) * Q (w j) z := by
    simp only [one_mul, ← hTraceCoeff, hCone z hz, hZero]
  have he : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have hUnit (a : ι → ℂ) := congrArg Complex.re
    (bodyFrameComplexCoulombCoefficient_of_unit m ν Z₁ Z₂ S U V u v a a e.val he k)
  have hEq := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
    m ν Z₁ Z₂ S U V u v 0 w (fun _ => 1) k h₁ h₂ hNe₁ hNe₂ hu hv hExpansion e.val he
  have hZeroReal := (hUnit (0 : ι → ℂ)).symm.trans
    (congrArg Complex.re (hZero (fun j => (e.val j : ℂ))))
  rw [hTraceCoeff, Complex.re_sum]
  simp_rw [Q, hUnit]
  simpa only [Complex.one_re, one_mul, hZeroReal, Complex.zero_re] using hEq.symm

open private psd_kronecker from Isomerization.CapCompressedMomentSupport in
set_option maxHeartbeats 6500000 in
/-- On a physical positive cap, a zero left dipole mean forces the
density into the common dipole kernel when the right factor is nonzero
somewhere on the cone. -/
theorem bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_density_support
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (A : Fin 3 → Matrix a a ℂ) (B : (Fin 3 → ℂ) → Matrix b b ℂ)
    (c : ℂ) (hc : c ≠ 0) (hB : Continuous B) (hBne : ∃ z ∈ complexNullCone, B z ≠ 0)
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty)
    (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) (hMean : ∀ i, (A i * ρ).trace = 0) :
    let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) k
    (∀ z ∈ complexNullCone, K.map (eval z) = c • ((∑ i, z i • A i) ⊗ₖ B z)) →
    (∀ e ∈ O, (K.map (eval fun i => (e.val i : ℂ))).PosSemidef) →
    ∀ i, A i * ρ = 0 := by
  intro K hCone hPos
  let u' (p : a × b) := u p.1
  let v' (p : a × b) := v p.2
  have hK := bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S U V u' v' k
  have hT := psd_kronecker hρ (Matrix.PosSemidef.one : (1 : Matrix b b ℂ).PosSemidef)
  have hTrace (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      (K.map (eval z) * (ρ ⊗ₖ (1 : Matrix b b ℂ))).trace = 0 := by
    have hA : ((∑ i, z i • A i) * ρ).trace = 0 := by
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, hMean,
        smul_zero, Finset.sum_const_zero]
    rw [hCone z hz, Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, hA, zero_mul, smul_zero]
  have hTraceReal := bodyFrameGroundComplexCoulombMatrix_trace_mul_re_eq_zero_of_nullCone
    m ν Z₁ Z₂ S U V u' v' h₁ h₂ hNe₁ hNe₂ (fun p => hu p.1) (fun p => hv p.2) k
    (ρ ⊗ₖ (1 : Matrix b b ℂ)) hT hTrace
  exact cap_linearPencil_density_support_of_nullFactor_of_re_trace_eq_zero K k hK A B c hc hB hBne hCone
    hO hOne ρ hρ hPos (fun e _ => hTraceReal e)

end Isomerization
