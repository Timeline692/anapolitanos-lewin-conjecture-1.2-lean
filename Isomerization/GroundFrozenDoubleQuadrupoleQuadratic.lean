import Isomerization.GroundQuadraticCapMatrix
import Isomerization.GroundCoulombCapRightDensitySupport
import Isomerization.CommonKernelTensorCompression

open Metric Set MvPolynomial
open scoped BigOperators Matrix ComplexOrder Kronecker InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

private theorem linearMatrixMoment_nonzero_on_complexNullCone
    {a : Type*} [Fintype a] [DecidableEq a]
    (A : Fin 3 → Matrix a a ℂ) (hA : ∃ i, A i ≠ 0) :
    ∃ e ∈ complexNullCone, (∑ i, e i • A i) ≠ 0 := by
  by_contra! h
  have hAction := linearMoment_mul_eq_zero_of_complexNullCone A (1 : Matrix a a ℂ)
    (fun e he => by rw [h e he, Matrix.zero_mul])
  obtain ⟨i, hi⟩ := hA
  exact hi (by simpa only [Matrix.mul_one] using hAction i)

open private trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero
  from Isomerization.CapCompressedMomentSupport in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
/-- At a neutral quadratic cap with two nonzero dipole families, cap
positivity forces zero-mean density support into the common kernels.
The frozen vector has no complement--complement component. -/
theorem groundQuadratic_cap_support_and_three_block_decomposition
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty) (z : a × b → ℂ) :
    let A := bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
    let B := bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun p : a × b => u p.1) (fun p : a × b => v p.2)
        w w e.val 2).re
    let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) 2
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    (∃ i, A i ≠ 0) → (∃ i, B i ≠ 0) →
    (∀ e ∈ O, ∀ w, 0 ≤ H e w) → (∀ e ∈ O, H e z ≤ 0) →
    (∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation A ρ = 0 → ∀ i, A i * ρ = 0) ∧
    (∀ ρ : Matrix b b ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation B ρ = 0 → ∀ i, B i * ρ = 0) ∧
    (∃ dA dB : Fin 3 → ℝ,
      (∑ i, dA i • (Vᴴ * A i * V)).PosDef ∧ (∑ i, dB i • (Xᴴ * B i * X)).PosDef) ∧
    (∀ e : Fin 3 → ℂ, K.map (eval e) *ᵥ z = 0) ∧
    (Vᴴ ⊗ₖ Xᴴ) *ᵥ z = 0 ∧
    z = (U ⊗ₖ W) *ᵥ ((Uᴴ ⊗ₖ Wᴴ) *ᵥ z) +
      (U ⊗ₖ X) *ᵥ ((Uᴴ ⊗ₖ Xᴴ) *ᵥ z) +
      (V ⊗ₖ W) *ᵥ ((Vᴴ ⊗ₖ Wᴴ) *ᵥ z) := by
  intro A B H K U V W X hAne hBne hNoNeg hFrozen
  let f (p : a × b) := u p.1
  let g (p : a × b) := v p.2
  let P := bodyFrameDipoleGroundPencil m ν false Z₁ 1 u
  let Q := bodyFrameDipoleGroundPencil m ν true Z₂ 1 v
  have hP (e : Fin 3 → ℂ) : P e = ∑ i, e i • A i := by
    simp only [P, A, bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
  have hQ (e : Fin 3 → ℂ) : Q e = ∑ i, e i • B i := by
    simp only [Q, B, bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply]
  have hPne : ∃ e ∈ complexNullCone, P e ≠ 0 := by
    simpa only [hP] using linearMatrixMoment_nonzero_on_complexNullCone A hAne
  have hQne : ∃ e ∈ complexNullCone, Q e ≠ 0 := by
    simpa only [hQ] using linearMatrixMoment_nonzero_on_complexNullCone B hBne
  have hAHerm (i : Fin 3) : (A i).IsHermitian :=
    bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν false Z₁ 1 u i
  have hBHerm (i : Fin 3) : (B i).IsHermitian :=
    bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ 1 v i
  have hK := bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S 1 1 f g 2
  have hCone (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      K.map (eval e) = (-3 : ℂ) • (P e ⊗ₖ Q e) :=
    eval_bodyFrameGroundComplexCoulombMatrix_two_eq_kroneckerDipoles m ν Z₁ Z₂ S 1 1 u v
      h₁ h₂ hN₁ hN₂ hu hv e he
  have hEval (e : UnitSpatialSphere) (w : a × b → ℂ) :
      (star w ⬝ᵥ K.map (eval fun i => (e.val i : ℂ)) *ᵥ w).re = H e w :=
    congrArg Complex.re (bodyFrameGroundComplexCoulombMatrix_identity_expectation_eq_actual
      m ν Z₁ Z₂ S f g h₁ h₂ hN₁.le hN₂.le (fun p => hu p.1) (fun p => hv p.2) 2 w w e)
  have hPos (e : UnitSpatialSphere) (he : e ∈ O) :
      (K.map (eval fun i => (e.val i : ℂ))).PosSemidef := by
    have hHerm : (K.map (eval fun i => (e.val i : ℂ))).IsHermitian :=
      bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit m ν Z₁ Z₂ S 1 1 f g h₁ h₂ hN₁.le hN₂.le
        (fun p => hu p.1) (fun p => hv p.2) 2 e.val (mem_sphere_zero_iff_norm.mp e.property)
    exact ⟨hHerm, fun w => RCLike.nonneg_iff.mpr
      ⟨(hNoNeg e he w).trans_eq (hEval e w).symm, hHerm.im_star_dotProduct_mulVec_self w⟩⟩
  have hSupportA (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) (_ : ρ.trace = 1)
      (hMean : mixedMomentExpectation A ρ = 0) : ∀ i, A i * ρ = 0 := by
    have hTrace (i : Fin 3) : (A i * ρ).trace = 0 :=
      trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hAHerm i) hρ.isHermitian (congrFun hMean i)
    exact bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_density_support m ν Z₁ Z₂ S 1 1 u v
      h₁ h₂ hN₁.le hN₂.le hu hv 2 A Q (-3) (by norm_num) Q.continuous_of_finiteDimensional hQne
      hO hOne ρ hρ hTrace
      (fun e he => (hCone e he).trans (congrArg (fun M => (-3 : ℂ) • (M ⊗ₖ Q e)) (hP e))) hPos
  have hSupportB (ρ : Matrix b b ℂ) (hρ : ρ.PosSemidef) (_ : ρ.trace = 1)
      (hMean : mixedMomentExpectation B ρ = 0) : ∀ i, B i * ρ = 0 := by
    have hTrace (i : Fin 3) : (B i * ρ).trace = 0 :=
      trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hBHerm i) hρ.isHermitian (congrFun hMean i)
    exact bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_right_density_support m ν Z₁ Z₂ S 1 1 u v
      h₁ h₂ hN₁.le hN₂.le hu hv 2 P B (-3) (by norm_num) P.continuous_of_finiteDimensional hPne
      hO hOne ρ hρ hTrace
      (fun e he => (hCone e he).trans (congrArg (fun M => (-3 : ℂ) • (P e ⊗ₖ M)) (hQ e))) hPos
  obtain ⟨dA, hDA⟩ := exists_posDef_commonKernel_orthogonal_compression A hAHerm hSupportA
  obtain ⟨dB, hDB⟩ := exists_posDef_commonKernel_orthogonal_compression B hBHerm hSupportB
  have hAction : ∀ e : Fin 3 → ℂ, K.map (eval e) *ᵥ z = 0 :=
    cap_homogeneous_mulVec_eq_zero K 2 hK hO hOne z hPos (fun e he => (hEval e z).trans_le (hFrozen e he))
  have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ((∑ i, e i • A i) ⊗ₖ (∑ i, e i • B i)) *ᵥ z = 0 := by
    have h := hAction e
    rw [hCone e he, hP e, hQ e, Matrix.smul_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hHH := commonKernel_complement_kronecker_coordinates_eq_zero A B hAHerm hBHerm
    z dA dB hDA hDB hTensor
  have hDecomp := submoduleOrthonormalBasisMatrix_kronecker_three_block_decomposition
    (matrixFamilyCommonKernel A) (matrixFamilyCommonKernel B) z hHH
  exact ⟨hSupportA, hSupportB, ⟨dA, dB, hDA, hDB⟩, hAction, hHH, hDecomp⟩

end Isomerization
