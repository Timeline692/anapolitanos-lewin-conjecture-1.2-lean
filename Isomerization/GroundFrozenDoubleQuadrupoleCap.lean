import Isomerization.GroundFrozenDoubleQuadrupoleCubicCollapse
import Isomerization.GroundFrozenDoubleQuadrupoleQuadratic
import Isomerization.GroundFrozenDoubleQuadrupoleOneZero
import Isomerization.GroundBilateralCubicTrial
import Isomerization.GroundCompressedLowerMomentCancellation
import Isomerization.GroundNeutralRayleighLeadingSign
import Isomerization.GroundIsometricBasisCombination

open Metric Set Matrix MvPolynomial
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem commonKernel_basis_projection_eq_one_of_zero
    {a j : Type*} [Fintype a] [DecidableEq a] (A : j → Matrix a a ℂ)
    (hA : ∀ i, A i = 0) :
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    W * Wᴴ = 1 := by
  intro W
  apply Matrix.ext_of_mulVec_single
  intro p
  rw [Matrix.one_mulVec]
  apply submoduleOrthonormalBasisMatrix_projection_mulVec_eq_of_mem
  exact (mem_matrixFamilyCommonKernel_toLp A _).2 (fun i => by rw [hA i, Matrix.zero_mulVec])

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 14500 in
set_option maxHeartbeats 34000000 in
/-- A physical frozen cap with maximal orders two and two supplies
a normalized negative quadratic trial, a normalized negative cubic
trial with vanishing lower coefficient in every frame, or an exact
reconstruction of the frozen state in the two common dipole kernels. -/
theorem groundDoubleQuadrupole_cap_negative_or_kernel
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hOrth₁ : Orthonormal ℂ (fun i => formEmbedding S.card (u i)))
    (hOrth₂ : Orthonormal ℂ (fun i => formEmbedding (n - S.card) (v i)))
    (ρ : GroundCoefficientMixture a) (τ : GroundCoefficientMixture b)
    (hMax₁ : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν false Z₁ u e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u e 2 ≠ 0)
    (hMax₂ : ∀ μ : GroundCoefficientMixture b,
      (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν true Z₂ v e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν true Z₂ v e 2 ≠ 0)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < 2, ρ.axialMoment m ν false Z₁ u e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < 2, τ.axialMoment m ν true Z₂ v e d = 0)
    {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty)
    (z : EuclideanSpace ℂ (a × b)) (dispersion : UnitSpatialSphere → ℂ) (C T : ℝ) :
    let f (p : a × b) := u p.1
    let g (p : a × b) := v p.2
    let A := bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
    let B := bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) (k : Fin 6) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S f g w w e.val k).re
    (∀ r > T, ∀ e ∈ O, assignmentNeutralRayleighValue m ν Z₁ Z₂ S f g e.val r
      (fun _ => dispersion e) z + C * r⁻¹ ^ 7 ≤ 0) →
    (∃ e ∈ O, ∃ ψ : EuclideanSpace ℂ (a × b), ‖ψ‖ = 1 ∧ H e (fun p => ψ p) 2 < 0) ∨
    (∃ e ∈ O, ∃ ψ : EuclideanSpace ℂ (a × b), ‖ψ‖ = 1 ∧ H e (fun p => ψ p) 3 < 0 ∧
      ∀ (F G : Spatial ≃ₗᵢ[ℝ] Spatial) (d : {e : Spatial // ‖e‖ = 1}) (j : Fin 4), j < 1 →
        (bodyFrameMultipoleMatrixCoefficient m ν (rotateConfiguration (nuclearFragment m ν false) F Z₁)
          (rotateConfiguration (nuclearFragment m ν true) G Z₂) S
          (fun i => rotateClosedForm S.card F (f i)) (fun i => rotateClosedForm (n - S.card) G (g i))
          (fun i => ψ i) (fun i => ψ i) d.val j.succ.succ).re = 0) ∨
    (fun i => z i) = (U ⊗ₖ W) *ᵥ ((Uᴴ ⊗ₖ Wᴴ) *ᵥ (fun i => z i)) := by
  intro f g A B U W H hCap
  let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
  let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
  let z₀ : a × b → ℂ := fun p => z p
  have hLowest (e : UnitSpatialSphere) (he : e ∈ O) (k : Fin 4)
      (hLow : ∀ j < k, neutralRayleighCoefficient m ν Z₁ Z₂ S f g e.val z (dispersion e) j = 0) :=
    neutralRayleighCoefficient_nonpositive_of_exterior_trial m ν Z₁ Z₂ S f g e.val z (dispersion e) C T k
      hLow (fun r hr => hCap r hr e he)
  have hSecond (e : UnitSpatialSphere) (he : e ∈ O) : H e z₀ 2 ≤ 0 := by
    have h := hLowest e he 0 (fun j hj => (Fin.not_lt_zero j hj).elim)
    simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  have hThird (e : UnitSpatialSphere) (he : e ∈ O) (hZero : H e z₀ 2 = 0) : H e z₀ 3 ≤ 0 := by
    have h := hLowest e he 1 (fun j hj => by
      obtain rfl : j = 0 := Fin.ext (by omega)
      simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using hZero)
    simpa only [neutralRayleighCoefficient, show (1 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  by_cases hNeg₂ : ∃ e ∈ O, ∃ w, H e w 2 < 0
  · obtain ⟨e, he, w, hw⟩ := hNeg₂
    obtain ⟨ψ, hψ, hNeg⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S f g w e.val 2 hw
    exact Or.inl ⟨e, he, ψ, hψ, hNeg⟩
  push_neg at hNeg₂
  have hQuadraticZero (e : UnitSpatialSphere) (he : e ∈ O) : H e z₀ 2 = 0 :=
    le_antisymm (hSecond e he) (hNeg₂ e he z₀)
  have hAllThird (e : UnitSpatialSphere) (he : e ∈ O) : H e z₀ 3 ≤ 0 :=
    hThird e he (hQuadraticZero e he)
  by_cases hSomeZero : (∀ i, A i = 0) ∨ (∀ i, B i = 0)
  · by_cases hNeg₃ : ∃ e ∈ O, ∃ w, H e w 3 < 0
    · obtain ⟨e, he, w, hw⟩ := hNeg₃
      obtain ⟨ψ, hψ, hNeg⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S f g w e.val 3 hw
      refine Or.inr (Or.inl ⟨e, he, ψ, hψ, hNeg, fun F G d j hj => ?_⟩)
      obtain rfl : j = 0 := Fin.ext (by omega)
      rcases hSomeZero with hl | hr
      · exact bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices m ν Z₁ Z₂ S F G u v
          h₁ h₂ hN₁.le hN₂ hu hv 2 (fun i => ψ i) d.val d.property
          (fun x _ l hl' => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
            m ν false Z₁ u h₁ hN₁ hu hl x l hl')
      · exact bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_right_dipoleKernel m ν Z₁ Z₂ S F G u v
          h₁ h₂ hN₁ hN₂.le hu hv (fun i => ψ i) d.val d.property
          (fun x _ l hl' => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
            m ν true Z₂ v h₂ hN₂ hv hr x l hl')
    push_neg at hNeg₃
    refine Or.inr (Or.inr ?_)
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul]
    by_cases hA₀ : ∀ i, A i = 0
    · rw [show U * Uᴴ = 1 from commonKernel_basis_projection_eq_one_of_zero A hA₀]
      have hTensor : (1 : Matrix a a ℂ) ⊗ₖ (W * Wᴴ) =
          ((1 : Matrix a a ℂ) ⊗ₖ W) * ((1 : Matrix a a ℂ) ⊗ₖ Wᴴ) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hTensor, ← Matrix.mulVec_mulVec]
      obtain ⟨L, hL⟩ := exists_posDef_quadrupole_test_of_zero_dipole_and_maximal_axial_order_two
        m ν false Z₁ u h₁ hN₁ hu hA₀ hMax₁
      exact (groundCubic_cap_right_commonKernel_of_left_zero_dipole m ν Z₁ Z₂ S u v
        h₁ h₂ hN₁ hN₂ hu hv hO hOne z₀ hA₀ L hL hNeg₃ hAllThird).2.2.2.2.2
    · have hB₀ := hSomeZero.resolve_left hA₀
      rw [show W * Wᴴ = 1 from commonKernel_basis_projection_eq_one_of_zero B hB₀]
      have hTensor : (U * Uᴴ) ⊗ₖ (1 : Matrix b b ℂ) =
          (U ⊗ₖ (1 : Matrix b b ℂ)) * (Uᴴ ⊗ₖ (1 : Matrix b b ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [hTensor, ← Matrix.mulVec_mulVec]
      obtain ⟨L, hL⟩ := exists_posDef_quadrupole_test_of_zero_dipole_and_maximal_axial_order_two
        m ν true Z₂ v h₂ hN₂ hv hB₀ hMax₂
      exact (groundCubic_cap_left_commonKernel_of_right_zero_dipole m ν Z₁ Z₂ S u v
        h₁ h₂ hN₁ hN₂ hu hv hO hOne z₀ hB₀ L hL hNeg₃ hAllThird).2.2.2.2.2
  have hAne : ∃ i, A i ≠ 0 := by
    by_contra! h
    exact hSomeZero (Or.inl h)
  have hBne : ∃ i, B i ≠ 0 := by
    by_contra! h
    exact hSomeZero (Or.inr h)
  obtain ⟨_, _, ⟨dA, dB, hDA, hDB⟩, _, hHH, _⟩ := groundQuadratic_cap_support_and_three_block_decomposition
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv hO hOne z₀ hAne hBne hNeg₂ hSecond
  let uK j := ∑ i, U i j • u i
  let uH j := ∑ i, V i j • u i
  let vK j := ∑ i, W i j • v i
  let vH j := ∑ i, X i j • v i
  have hU : Uᴴ * U = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel A)
  have hV : Vᴴ * V = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel A)ᗮ
  have hW : Wᴴ * W = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel B)
  have hX : Xᴴ * X = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel B)ᗮ
  have huK : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (uK i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν false) Z₁ u U hU hu hOrth₁).2
  have huH : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (uH i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν false) Z₁ u V hV hu hOrth₁).2
  have hvK : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (vK i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν true) Z₂ v W hW hv hOrth₂).2
  have hvH : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (vH i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν true) Z₂ v X hX hv hOrth₂).2
  have hKU : ∀ i, A i * U = 0 := matrixFamilyCommonKernel_basisMatrix_mul_eq_zero A
  have hKW : ∀ i, B i * W = 0 := matrixFamilyCommonKernel_basisMatrix_mul_eq_zero B
  have hDipU (i : Fin 3) : bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 uK i = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν false Z₁ 1 u uK U (fun _ => rfl)
      h₁ hN₁.le hu huK, Matrix.mul_assoc, hKU, Matrix.mul_zero]
  have hDipW (i : Fin 3) : bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 vK i = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν true Z₂ 1 v vK W (fun _ => rfl)
      h₂ hN₂.le hv hvK, Matrix.mul_assoc, hKW, Matrix.mul_zero]
  by_cases hNegKH : ∃ e ∈ O, ∃ w, H e ((U ⊗ₖ X) *ᵥ w) 3 < 0
  · obtain ⟨e, he, w, hw⟩ := hNegKH
    have hEq := bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination m ν Z₁ Z₂ S 1 1
      u v uK vH U X (fun _ => rfl) (fun _ => rfl) h₁ h₂ hN₁.le hN₂.le hu hv huK hvH
      w 3 e.val (mem_sphere_zero_iff_norm.mp e.property)
    simp only [rotateConfiguration_one, rotateClosedForm_one] at hEq
    obtain ⟨ψ, hψ, hNeg, hLow⟩ := exists_ambient_cubicTrial_of_bilateralCompression_and_either_zero_dipole
      m ν Z₁ Z₂ S u v uK vH U X h₁ h₂ hN₁ hN₂ hu hv huK hvH hU hX (fun _ => rfl) (fun _ => rfl)
      (Or.inl hDipU) w e (hEq.trans_lt hw)
    exact Or.inr (Or.inl ⟨e, he, ψ, hψ, hNeg, hLow⟩)
  by_cases hNegHK : ∃ e ∈ O, ∃ w, H e ((V ⊗ₖ W) *ᵥ w) 3 < 0
  · obtain ⟨e, he, w, hw⟩ := hNegHK
    have hEq := bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination m ν Z₁ Z₂ S 1 1
      u v uH vK V W (fun _ => rfl) (fun _ => rfl) h₁ h₂ hN₁.le hN₂.le hu hv huH hvK
      w 3 e.val (mem_sphere_zero_iff_norm.mp e.property)
    simp only [rotateConfiguration_one, rotateClosedForm_one] at hEq
    obtain ⟨ψ, hψ, hNeg, hLow⟩ := exists_ambient_cubicTrial_of_bilateralCompression_and_either_zero_dipole
      m ν Z₁ Z₂ S u v uH vK V W h₁ h₂ hN₁ hN₂ hu hv huH hvK hV hW (fun _ => rfl) (fun _ => rfl)
      (Or.inr hDipW) w e (hEq.trans_lt hw)
    exact Or.inr (Or.inl ⟨e, he, ψ, hψ, hNeg, hLow⟩)
  push_neg at hNegKH hNegHK
  obtain ⟨L, hL, _⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two
    m ν false Z₁ u h₁ hN₁ hu uK U hU (fun _ => rfl) hKU hMax₁ ρ (fun e he => hLow₁ e he 1 (by decide))
  obtain ⟨R, hR, _⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two
    m ν true Z₂ v h₂ hN₂ hv vK W hW (fun _ => rfl) hKW hMax₂ τ (fun e he => hLow₂ e he 1 (by decide))
  exact Or.inr (Or.inr (groundCubic_cap_reconstruct_in_both_commonKernels
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv hO hOne z₀ dA dB L R
    huK hvK hL hR hDA hDB hHH hAllThird hNegKH hNegHK))

end Isomerization
