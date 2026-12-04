import Isomerization.GroundFrozenQuadrupoleCapIdentities
import Isomerization.GroundQuadrupoleCapFaithfulness
import Isomerization.GroundCoulombCapRightDensitySupport
import Isomerization.TensorQuadrupoleKernelReduction

open Set MvPolynomial Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

open private analyticOnNhd_quadraticMatrixMoment from Isomerization.CapMomentKernelStep in
private theorem continuous_quadraticMatrixMoment {a : Type*} (T : Fin 3 → Fin 3 → Matrix a a ℂ) :
    Continuous (fun e : Fin 3 → ℂ => ∑ i, ∑ j, (e i * e j) • T i j) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    continuousOn_univ.mp (analyticOnNhd_quadraticMatrixMoment T i j).continuousOn

section

variable {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty) (z : a × b → ℂ)

local notation "A₁" => bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
local notation "B₁" => bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
local notation "K[" k "]" => bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1
  (fun p : a × b => u (Prod.fst p)) (fun p : a × b => v (Prod.snd p)) k
local notation "H₃" => (fun (e : UnitSpatialSphere) (w : a × b → ℂ) =>
  Complex.re (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
    (fun p : a × b => u (Prod.fst p)) (fun p : a × b => v (Prod.snd p)) w w (Subtype.val e) 3))

open private trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero
  from Isomerization.CapCompressedMomentSupport

include h₁ h₂ hN₁ hN₂ hu hv hO hOne in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12500000 in
/-- With zero right dipoles and a definite right quadrupole test,
nonnegative cubic cap operators confine the frozen state to the left
dipole kernel tensored with the full right family. -/
theorem groundCubic_cap_left_commonKernel_of_right_zero_dipole
    [Nonempty b] (hZero : ∀ i, B₁ i = 0) (L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (hQL : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) L v).PosDef)
    (hNo : ∀ e ∈ O, ∀ w, 0 ≤ H₃ e w) (hFrozen : ∀ e ∈ O, H₃ e z ≤ 0) :
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A₁)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A₁)ᗮ
    (∀ e : Fin 3 → ℂ, K[2].map (eval e) = 0) ∧
    (∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation A₁ ρ = 0 → ∀ i, A₁ i * ρ = 0) ∧
    (∃ d : Fin 3 → ℝ, (∑ i, d i • (Vᴴ * A₁ i * V)).PosDef) ∧
    (∀ e : Fin 3 → ℂ, K[3].map (eval e) *ᵥ z = 0) ∧
    (Vᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z = 0 ∧
    z = (U ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ ((Uᴴ ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ z) := by
  intro U V
  let T (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates
    (bodyFrameChargeQuadrupole m ν true Z₂) v (i, j)
  let R (e : Fin 3 → ℂ) := ∑ i, ∑ j, (e i * e j) • T i j
  have hAxial (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 2 v = R e := by
    simpa only [R, T, Fintype.sum_prod_type] using
      bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone m ν true Z₂ v h₂ hN₂.le hv e he
  have hRne : ∃ e ∈ complexNullCone, R e ≠ 0 := by
    obtain ⟨e, he, hne⟩ := exists_bodyFrameAxialQuadrupole_nonzero_on_cone_of_posDef_test
      m ν true Z₂ v h₂ hN₂.le hv L hQL
    exact ⟨e, he, fun h => hne ((hAxial e he).trans h)⟩
  have hCone (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      K[3].map (eval e) = (15 / 2 : ℂ) • ((∑ i, e i • A₁ i) ⊗ₖ R e) := by
    rw [eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks
      m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv e he]
    rw [hAxial e he]
    simp only [hZero, smul_zero, Finset.sum_const_zero, Matrix.kronecker_zero, add_zero]
  obtain ⟨hPos, hAction⟩ := groundIdentityCap_psd_and_mulVec_eq_zero_of_actual_expectations
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv 3 hO hOne z hNo hFrozen
  have hAHerm (i : Fin 3) : (A₁ i).IsHermitian :=
    bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν false Z₁ 1 u i
  have hSupport (ρ : Matrix a a ℂ) (hρ : ρ.PosSemidef) (_ : ρ.trace = 1)
      (hMean : mixedMomentExpectation A₁ ρ = 0) : ∀ i, A₁ i * ρ = 0 := by
    have hTrace (i : Fin 3) : (A₁ i * ρ).trace = 0 :=
      trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hAHerm i) hρ.isHermitian (congrFun hMean i)
    exact bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_density_support
      m ν Z₁ Z₂ S 1 1 u v h₁ h₂ hN₁.le hN₂.le hu hv 3 A₁ R (15 / 2) (by norm_num)
      (continuous_quadraticMatrixMoment T) hRne hO hOne ρ hρ hTrace hCone hPos
  obtain ⟨d, hD⟩ := exists_posDef_commonKernel_orthogonal_compression A₁ hAHerm hSupport
  obtain ⟨hSym, hTrace⟩ := bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground
    m ν true Z₂ v h₂ hN₂.le hv
  have hKernel (w : b → ℂ) (hKill : ∀ i j, T i j *ᵥ w = 0) : w = 0 :=
    eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
      m ν true Z₂ v h₂ hN₂.le hv L w hQL (fun p => hKill p.1 p.2)
  have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ((∑ i, e i • A₁ i) ⊗ₖ R e) *ᵥ z = 0 := by
    have h := hAction e
    rw [hCone e he, Matrix.smul_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  obtain ⟨hCoords, hRec⟩ := leftCommonKernel_reconstruct_of_pencil_kronecker_quadraticMoment
    A₁ hAHerm T hSym hTrace hKernel z d hD hTensor
  exact ⟨groundQuadratic_identity_eq_zero_of_one_zero_dipole m ν Z₁ Z₂ S u v
    h₁ h₂ hN₁ hN₂ hu hv (Or.inr hZero), hSupport, ⟨d, hD⟩, hAction, hCoords, hRec⟩

include h₁ h₂ hN₁ hN₂ hu hv hO hOne in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12500000 in
/-- The same physical reduction with zero dipoles on the left. The
original nuclear labels, shapes and coefficient index order are retained. -/
theorem groundCubic_cap_right_commonKernel_of_left_zero_dipole
    [Nonempty a] (hZero : ∀ i, A₁ i = 0) (L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (hQL : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hNo : ∀ e ∈ O, ∀ w, 0 ≤ H₃ e w) (hFrozen : ∀ e ∈ O, H₃ e z ≤ 0) :
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B₁)
    let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B₁)ᗮ
    (∀ e : Fin 3 → ℂ, K[2].map (eval e) = 0) ∧
    (∀ ρ : Matrix b b ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation B₁ ρ = 0 → ∀ i, B₁ i * ρ = 0) ∧
    (∃ d : Fin 3 → ℝ, (∑ i, d i • (Xᴴ * B₁ i * X)).PosDef) ∧
    (∀ e : Fin 3 → ℂ, K[3].map (eval e) *ᵥ z = 0) ∧
    ((1 : Matrix a a ℂ) ⊗ₖ Xᴴ) *ᵥ z = 0 ∧
    z = ((1 : Matrix a a ℂ) ⊗ₖ W) *ᵥ (((1 : Matrix a a ℂ) ⊗ₖ Wᴴ) *ᵥ z) := by
  intro W X
  let T (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates
    (bodyFrameChargeQuadrupole m ν false Z₁) u (i, j)
  let R (e : Fin 3 → ℂ) := ∑ i, ∑ j, (e i * e j) • T i j
  have hAxial (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u = R e := by
    simpa only [R, T, Fintype.sum_prod_type] using
      bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone m ν false Z₁ u h₁ hN₁.le hu e he
  have hRne : ∃ e ∈ complexNullCone, R e ≠ 0 := by
    obtain ⟨e, he, hne⟩ := exists_bodyFrameAxialQuadrupole_nonzero_on_cone_of_posDef_test
      m ν false Z₁ u h₁ hN₁.le hu L hQL
    exact ⟨e, he, fun h => hne ((hAxial e he).trans h)⟩
  have hCone (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      K[3].map (eval e) = (-15 / 2 : ℂ) • (R e ⊗ₖ (∑ i, e i • B₁ i)) := by
    rw [eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks
      m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv e he]
    rw [hAxial e he]
    simp only [hZero, smul_zero, Finset.sum_const_zero, Matrix.zero_kronecker, zero_add]
  obtain ⟨hPos, hAction⟩ := groundIdentityCap_psd_and_mulVec_eq_zero_of_actual_expectations
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv 3 hO hOne z hNo hFrozen
  have hBHerm (i : Fin 3) : (B₁ i).IsHermitian :=
    bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ 1 v i
  have hSupport (ρ : Matrix b b ℂ) (hρ : ρ.PosSemidef) (_ : ρ.trace = 1)
      (hMean : mixedMomentExpectation B₁ ρ = 0) : ∀ i, B₁ i * ρ = 0 := by
    have hTrace (i : Fin 3) : (B₁ i * ρ).trace = 0 :=
      trace_mul_eq_zero_of_hermitian_re_trace_mul_eq_zero (hBHerm i) hρ.isHermitian (congrFun hMean i)
    exact bodyFrameGroundComplexCoulombMatrix_cap_linearPencil_right_density_support
      m ν Z₁ Z₂ S 1 1 u v h₁ h₂ hN₁.le hN₂.le hu hv 3 R B₁ (-15 / 2) (by norm_num)
      (continuous_quadraticMatrixMoment T) hRne hO hOne ρ hρ hTrace hCone hPos
  obtain ⟨d, hD⟩ := exists_posDef_commonKernel_orthogonal_compression B₁ hBHerm hSupport
  obtain ⟨hSym, hTrace⟩ := bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground
    m ν false Z₁ u h₁ hN₁.le hu
  have hKernel (w : a → ℂ) (hKill : ∀ i j, T i j *ᵥ w = 0) : w = 0 :=
    eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
      m ν false Z₁ u h₁ hN₁.le hu L w hQL (fun p => hKill p.1 p.2)
  have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      (R e ⊗ₖ (∑ i, e i • B₁ i)) *ᵥ z = 0 := by
    have h := hAction e
    rw [hCone e he, Matrix.smul_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  obtain ⟨hCoords, hRec⟩ := rightCommonKernel_reconstruct_of_quadraticMoment_kronecker_pencil
    T hSym hTrace hKernel B₁ hBHerm z d hD hTensor
  exact ⟨groundQuadratic_identity_eq_zero_of_one_zero_dipole m ν Z₁ Z₂ S u v
    h₁ h₂ hN₁ hN₂ hu hv (Or.inl hZero), hSupport, ⟨d, hD⟩, hAction, hCoords, hRec⟩

end
end Isomerization
