import Isomerization.GroundCoulombCapDensitySupport

open Set MvPolynomial
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker

noncomputable section
namespace Isomerization

set_option warningAsError true

open private analyticOnNhd_linearMatrixMoment from Isomerization.CapMomentKernelStep in
/-- A nonzero left factor on the cone detects the action of each
right linear moment on the right density range. -/
theorem linearMoment_kronecker_annihilates_right_density_range
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    (A : (Fin 3 → ℂ) → Matrix a a ℂ) (B : Fin 3 → Matrix b b ℂ)
    (hA : Continuous A) (hAne : ∃ e ∈ complexNullCone, A e ≠ 0) (ρ : Matrix b b ℂ)
    (hZero : ∀ e ∈ complexNullCone,
      (A e ⊗ₖ (∑ i, e i • B i)) * ((1 : Matrix a a ℂ) ⊗ₖ ρ) = 0) :
    ∀ i, B i * ρ = 0 := by
  obtain ⟨e₀, he₀, hA₀⟩ := hAne
  obtain ⟨p, q, hpq⟩ : ∃ p q, A e₀ p q ≠ 0 := by
    by_contra! h
    exact hA₀ (Matrix.ext h)
  have hCont : Continuous (fun e => A e p q) := (continuous_apply_apply p q).comp hA
  apply linearMoment_mul_eq_zero_of_complexNullCone B ρ
  intro e he
  ext i j
  have hAnalytic : AnalyticOnNhd ℂ (fun z : Fin 3 → ℂ => ((∑ l, z l • B l) * ρ) i j) univ := by
    simp only [Matrix.mul_apply]
    exact Finset.univ.analyticOnNhd_fun_sum fun k _ =>
      ((analyticOnNhd_linearMatrixMoment B i k).mul analyticOnNhd_const)
  refine eq_zero_on_complexNullCone_of_nonzero_test hCont hAnalytic he₀ hpq ?_ e he
  intro z hz hzpq
  have hTensor : A z ⊗ₖ ((∑ l, z l • B l) * ρ) = 0 := by
    rw [← Matrix.mul_one (A z), Matrix.mul_kronecker_mul]
    exact hZero z hz
  have hEntry : A z p q * ((∑ l, z l • B l) * ρ) i j = 0 :=
    congrArg (fun M : Matrix (a × b) (a × b) ℂ => M (p, i) (q, j)) hTensor
  exact (mul_eq_zero.mp hEntry).resolve_left hzpq

open private psd_kronecker from Isomerization.CapCompressedMomentSupport in
set_option maxHeartbeats 6500000 in
/-- A zero right dipole mean in a positive physical cap forces the
right density support into the common dipole kernel. The factor on
the left only needs a nonzero value on the cone. -/
theorem bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_right_density_support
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
    (k : Fin 6) (A : (Fin 3 → ℂ) → Matrix a a ℂ) (B : Fin 3 → Matrix b b ℂ)
    (c : ℂ) (hc : c ≠ 0) (hA : Continuous A) (hAne : ∃ z ∈ complexNullCone, A z ≠ 0)
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty)
    (ρ : Matrix b b ℂ) (hρ : ρ.PosSemidef) (hMean : ∀ i, (B i * ρ).trace = 0) :
    let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) k
    (∀ z ∈ complexNullCone, K.map (eval z) = c • (A z ⊗ₖ (∑ i, z i • B i))) →
    (∀ e ∈ O, (K.map (eval fun i => (e.val i : ℂ))).PosSemidef) →
    ∀ i, B i * ρ = 0 := by
  intro K hCone hPos
  let u' (p : a × b) := u p.1
  let v' (p : a × b) := v p.2
  have hK := bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S U V u' v' k
  have hT := psd_kronecker (Matrix.PosSemidef.one : (1 : Matrix a a ℂ).PosSemidef) hρ
  have hTrace (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
      (K.map (eval z) * ((1 : Matrix a a ℂ) ⊗ₖ ρ)).trace = 0 := by
    have hB : ((∑ i, z i • B i) * ρ).trace = 0 := by
      simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, hMean,
        smul_zero, Finset.sum_const_zero]
    rw [hCone z hz, Matrix.smul_mul, Matrix.trace_smul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, hB, mul_zero, smul_zero]
  have hTraceReal := bodyFrameGroundComplexCoulombMatrix_trace_mul_re_eq_zero_of_nullCone
    m ν Z₁ Z₂ S U V u' v' h₁ h₂ hNe₁ hNe₂ (fun p => hu p.1) (fun p => hv p.2) k
    ((1 : Matrix a a ℂ) ⊗ₖ ρ) hT hTrace
  have hAction := cap_homogeneous_mul_eq_zero_of_re_trace_eq_zero K k.val hK hO hOne
    ((1 : Matrix a a ℂ) ⊗ₖ ρ) hT hPos (fun e _ => hTraceReal e)
  apply linearMoment_kronecker_annihilates_right_density_range A B hA hAne ρ
  intro z hz
  have h := hAction z
  rw [hCone z hz, Matrix.smul_mul] at h
  exact (smul_eq_zero.mp h).resolve_left hc

end Isomerization
