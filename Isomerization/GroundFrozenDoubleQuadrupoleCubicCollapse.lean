import Isomerization.GroundFrozenDoubleQuadrupoleCubicKernel
import Isomerization.GroundQuadrupoleCapFaithfulness
import Isomerization.TensorQuadrupoleKernelReduction

open Set Matrix
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder

noncomputable section
set_option warningAsError true
namespace Isomerization

open private cartesianMatrixPencil cartesianMatrixPencil_apply cartesianMatrixPencil_isHermitian_real
  cartesianMatrixPencil_real_eq_sum from Isomerization.CommonKernelTensorCompression in
set_option maxRecDepth 13000 in
set_option maxHeartbeats 19000000 in
/-- With positive quadrupole tests on the common kernels and positive
dipole tests on their complements, the two cubic block identities
force the frozen vector into the product of the common dipole kernels. -/
theorem groundCubic_cap_reconstruct_in_both_commonKernels
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty) (z : a × b → ℂ)
    (dA dB : Fin 3 → ℝ) (L R : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ) :
    let A := bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
    let B := bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    let uK j := ∑ i, U i j • u i
    let vK j := ∑ i, W i j • v i
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun p : a × b => u p.1) (fun p : a × b => v p.2)
        w w e.val 3).re
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (uK i)) →
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (vK i)) →
    (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L uK).PosDef →
    (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R vK).PosDef →
    (∑ i, dA i • (Vᴴ * A i * V)).PosDef →
    (∑ i, dB i • (Xᴴ * B i * X)).PosDef →
    (Vᴴ ⊗ₖ Xᴴ) *ᵥ z = 0 →
    (∀ e ∈ O, H e z ≤ 0) →
    (∀ e ∈ O, ∀ w, 0 ≤ H e ((U ⊗ₖ X) *ᵥ w)) →
    (∀ e ∈ O, ∀ w, 0 ≤ H e ((V ⊗ₖ W) *ᵥ w)) →
    z = (U ⊗ₖ W) *ᵥ ((Uᴴ ⊗ₖ Wᴴ) *ᵥ z) := by
  intro A B U V W X uK vK H huK hvK hQuadA hQuadB hDA hDB hHH hf hPos₁ hPos₂
  let P := cartesianMatrixPencil (fun i => Vᴴ * A i * V)
  let Q := cartesianMatrixPencil (fun i => Xᴴ * B i * X)
  let TA (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν false Z₁) uK (i, j)
  let TB (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν true Z₂) vK (i, j)
  let z₁ := (Uᴴ ⊗ₖ Xᴴ) *ᵥ z
  let z₂ := (Vᴴ ⊗ₖ Wᴴ) *ᵥ z
  let zSwap := z₁ ∘ Prod.swap
  have hPA (d : Fin 3 → ℝ) : (P (fun i => (d i : ℂ))).IsHermitian :=
    cartesianMatrixPencil_isHermitian_real _ (fun i => Matrix.isHermitian_conjTranspose_mul_mul V
      (bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν false Z₁ 1 u i)) d
  have hPB (d : Fin 3 → ℝ) : (Q (fun i => (d i : ℂ))).IsHermitian :=
    cartesianMatrixPencil_isHermitian_real _ (fun i => Matrix.isHermitian_conjTranspose_mul_mul X
      (bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ 1 v i)) d
  have hDefA : (P (fun i => (dA i : ℂ))).PosDef := (cartesianMatrixPencil_real_eq_sum _ dA).symm ▸ hDA
  have hDefB : (Q (fun i => (dB i : ℂ))).PosDef := (cartesianMatrixPencil_real_eq_sum _ dB).symm ▸ hDB
  obtain ⟨hSymA, hTraceA⟩ := bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground
    m ν false Z₁ uK h₁ hN₁.le huK
  obtain ⟨hSymB, hTraceB⟩ := bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground
    m ν true Z₂ vK h₂ hN₂.le hvK
  have hAction := groundCubic_cap_mixed_commonKernel_blocks_annihilate
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv hO hOne z hHH hf hPos₁ hPos₂
  have hFormulaA (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      Uᴴ * bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u * U =
        ∑ i, ∑ j, (e i * e j) • TA i j := by
    rw [← bodyFrameComplexAxialGroundMatrix_basisCombination m ν false Z₁ 1 u uK U (fun _ => rfl)
      h₁ hN₁.le hu]
    have h := bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone
      m ν false Z₁ uK h₁ hN₁.le huK e he
    rw [Fintype.sum_prod_type] at h
    exact h
  have hFormulaB (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      Wᴴ * bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 2 v * W =
        ∑ i, ∑ j, (e i * e j) • TB i j := by
    rw [← bodyFrameComplexAxialGroundMatrix_basisCombination m ν true Z₂ 1 v vK W (fun _ => rfl)
      h₂ hN₂.le hv]
    have h := bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone
      m ν true Z₂ vK h₂ hN₂.le hvK e he
    rw [Fintype.sum_prod_type] at h
    exact h
  have hOneZero : zSwap = 0 := by
    apply eq_zero_of_definitePencil_kronecker_quadraticMoment Q hPB dB hDefB TA hSymA hTraceA
      (fun w hw => eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
        m ν false Z₁ uK h₁ hN₁.le huK L w hQuadA (fun l => hw l.1 l.2)) zSwap
    intro e he
    have h := (hAction e he).1
    change ((Uᴴ * bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u * U) ⊗ₖ
      (Xᴴ * (∑ i, e i • B i) * X)) *ᵥ z₁ = 0 at h
    rw [hFormulaA e he] at h
    have hQ : Q e = Xᴴ * (∑ i, e i • B i) * X := by
      simp only [Q, cartesianMatrixPencil_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    change (Q e ⊗ₖ (∑ i, ∑ j, (e i * e j) • TA i j)) *ᵥ (fun p => z₁ (p.2, p.1)) = 0
    rw [kronecker_mulVec_swap, hQ, h]
    rfl
  have hOne' : z₁ = 0 := funext fun p => congrFun hOneZero (p.2, p.1)
  have hTwoZero : z₂ = 0 := by
    apply eq_zero_of_definitePencil_kronecker_quadraticMoment P hPA dA hDefA TB hSymB hTraceB
      (fun w hw => eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
        m ν true Z₂ vK h₂ hN₂.le hvK R w hQuadB (fun l => hw l.1 l.2)) z₂
    intro e he
    have h := (hAction e he).2
    change ((Vᴴ * (∑ i, e i • A i) * V) ⊗ₖ
      (Wᴴ * bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 2 v * W)) *ᵥ z₂ = 0 at h
    rw [hFormulaB e he] at h
    simpa only [P, cartesianMatrixPencil_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] using h
  have h := submoduleOrthonormalBasisMatrix_kronecker_three_block_decomposition
    (matrixFamilyCommonKernel A) (matrixFamilyCommonKernel B) z hHH
  change z = (U ⊗ₖ W) *ᵥ ((Uᴴ ⊗ₖ Wᴴ) *ᵥ z) + (U ⊗ₖ X) *ᵥ z₁ + (V ⊗ₖ W) *ᵥ z₂ at h
  simpa only [hOne', hTwoZero, Matrix.mulVec_zero, add_zero] using h

end Isomerization
