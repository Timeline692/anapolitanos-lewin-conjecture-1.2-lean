import Isomerization.CommonKernelCubicTensorBlocks
import Isomerization.CommonKernelTensorCompression
import Isomerization.GroundBilateralBasisCoulombCompression
import Isomerization.GroundCapLowerAxialMatrices
import Isomerization.GroundDiagonalHarmonicPolarization
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open MvPolynomial Matrix
open scoped BigOperators Matrix Kronecker InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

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

local notation "LeftDipole" => bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
local notation "RightDipole" => bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
local notation "LeftKernel" => matrixFamilyCommonKernel LeftDipole
local notation "RightKernel" => matrixFamilyCommonKernel RightDipole
local notation "K[" k "]" => bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1
  (fun p : a × b => u (Prod.fst p)) (fun p : a × b => v (Prod.snd p)) k

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 9500000 in
/-- At degree three, the null-cone Coulomb matrix of two neutral
fragments is the sum of the two dipole–quadrupole bidegrees. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let L₁ := ∑ i, e i • LeftDipole i
    let R₁ := ∑ j, e j • RightDipole j
    let L₂ := bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u
    let R₂ := bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 2 v
    K[3].map (eval e) = (15 / 2 : ℂ) • (L₁ ⊗ₖ R₂) + (-15 / 2 : ℂ) • (L₂ ⊗ₖ R₁) := by
  intro L₁ R₁ L₂ R₂
  let A (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j u
  let B (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e j v
  have hA₀ : A 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν false Z₁ 1 e u hN₁
  have hB₀ : B 0 = 0 := bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν true Z₂ 1 e v hN₂
  have hA₁ : A 1 = L₁ := bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν false Z₁ 1 h₁ hN₁.le u hu e
  have hB₁ : B 1 = R₁ := bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ 1 h₂ hN₂.le v hv e
  have h := eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum
    m ν Z₁ Z₂ S 1 1 u v h₁ h₂ hN₁.le hN₂.le hu hv 3 e he
  change K[3].map (eval e) = (-5 / 2 : ℂ) • ∑ j ∈ Finset.range 4,
    ((-1 : ℂ) ^ j * ((3 : ℕ).choose j : ℂ)) • (A j ⊗ₖ B (3 - j)) at h
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA₀, hB₀, hA₁, hB₁,
    Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, add_zero, zero_add,
    smul_add, smul_smul, show A 2 = L₂ from rfl, show B 2 = R₂ from rfl]
  norm_num [Nat.choose]

private theorem dotProduct_mulVec_eq_sum_of_three_blocks
    {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    (M : Matrix i i ℂ) (X : Matrix i j ℂ) (Y : Matrix i k ℂ) (Z : Matrix i l ℂ)
    (x : j → ℂ) (y : k → ℂ) (z : l → ℂ)
    (hL : Xᴴ * M = 0) (hR : M * X = 0)
    (hYZ : Yᴴ * M * Z = 0) (hZY : Zᴴ * M * Y = 0) :
    let t := X *ᵥ x + Y *ᵥ y + Z *ᵥ z
    star t ⬝ᵥ M *ᵥ t =
      (star (Y *ᵥ y) ⬝ᵥ M *ᵥ (Y *ᵥ y)) + (star (Z *ᵥ z) ⬝ᵥ M *ᵥ (Z *ᵥ z)) := by
  intro t
  have hX (w : i → ℂ) : star (X *ᵥ x) ⬝ᵥ M *ᵥ w = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hL, Matrix.zero_mulVec, dotProduct_zero]
  have hMX : M *ᵥ (X *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec, hR, Matrix.zero_mulVec]
  have hCrossY : star (Y *ᵥ y) ⬝ᵥ M *ᵥ (Z *ᵥ z) = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hYZ, Matrix.zero_mulVec, dotProduct_zero]
  have hCrossZ : star (Z *ᵥ z) ⬝ᵥ M *ᵥ (Y *ᵥ y) = 0 := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hZY, Matrix.zero_mulVec, dotProduct_zero]
  simp only [t, star_add, Matrix.mulVec_add, hMX, zero_add, add_dotProduct, dotProduct_add,
    hX, hCrossY, hCrossZ, add_zero]

include h₁ h₂ hN₁ hN₂ hu hv in
open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 13000000 in
/-- With the double-complement coordinate absent, the real cubic
coefficient is the sum of the exact physical cubic coefficients in the
two mixed kernel–complement blocks. -/
theorem groundCubic_real_eq_sum_of_mixed_commonKernel_blocks
    (z : a × b → ℂ) (e : Spatial) (he : ‖e‖ = 1) :
    let U := submoduleOrthonormalBasisMatrix LeftKernel
    let V := submoduleOrthonormalBasisMatrix LeftKernelᗮ
    let W := submoduleOrthonormalBasisMatrix RightKernel
    let X := submoduleOrthonormalBasisMatrix RightKernelᗮ
    let H (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
        (fun i : a × b => u i.1) (fun i : a × b => v i.2) w w e 3).re
    (Vᴴ ⊗ₖ Xᴴ) *ᵥ z = 0 →
    H z = H ((U ⊗ₖ X) *ᵥ ((Uᴴ ⊗ₖ Xᴴ) *ᵥ z)) + H ((V ⊗ₖ W) *ᵥ ((Vᴴ ⊗ₖ Wᴴ) *ᵥ z)) := by
  intro U V W X H hHH
  let z₀ := (Uᴴ ⊗ₖ Wᴴ) *ᵥ z
  let z₁ := (Uᴴ ⊗ₖ Xᴴ) *ᵥ z
  let z₂ := (Vᴴ ⊗ₖ Wᴴ) *ᵥ z
  let w₁ := (U ⊗ₖ X) *ᵥ z₁
  let w₂ := (V ⊗ₖ W) *ᵥ z₂
  let w : Bool → a × b → ℂ := Bool.rec w₁ w₂
  have hDecomp := submoduleOrthonormalBasisMatrix_kronecker_three_block_decomposition
    LeftKernel RightKernel z hHH
  change z = (U ⊗ₖ W) *ᵥ z₀ + w₁ + w₂ at hDecomp
  have hA := bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν false Z₁ 1 u
  have hB := bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ 1 v
  have hCone (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S 1 1 (fun i : a × b => u i.1) (fun i : a × b => v i.2)
        z z d 3 = ∑ j : Bool, (1 : ℂ) * bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S 1 1
          (fun i : a × b => u i.1) (fun i : a × b => v i.2) (w j) (w j) d 3 := by
    let T := K[3].map (eval d)
    have hT := eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks
      m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv d hd
    let L₂ := bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 d 2 u
    let R₂ := bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 d 2 v
    obtain ⟨hL, hR, hYZ, hZY, _, _⟩ := matrixFamilyCommonKernel_cubic_tensor_block_restrictions
      LeftDipole RightDipole hA hB L₂ R₂ d (15 / 2) (-15 / 2)
    have hT' : T = (15 / 2 : ℂ) • ((∑ i, d i • LeftDipole i) ⊗ₖ R₂) +
        (-15 / 2 : ℂ) • (L₂ ⊗ₖ (∑ i, d i • RightDipole i)) := hT
    have hForm := bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S 1 1
      (fun i : a × b => u i.1) (fun i : a × b => v i.2) h₁ h₂ hN₁.le hN₂.le
      (fun i => hu i.1) (fun i => hv i.2)
    simp only [Fintype.sum_bool, one_mul, w]
    rw [← hForm, ← hForm, ← hForm]
    have h := dotProduct_mulVec_eq_sum_of_three_blocks T (U ⊗ₖ W) (U ⊗ₖ X) (V ⊗ₖ W) z₀ z₁ z₂
      (by rw [hT']; exact hL) (by rw [hT']; exact hR)
      (by rw [hT']; exact hYZ) (by rw [hT']; exact hZY)
    change star ((U ⊗ₖ W) *ᵥ z₀ + w₁ + w₂) ⬝ᵥ T *ᵥ ((U ⊗ₖ W) *ᵥ z₀ + w₁ + w₂) =
      (star w₁ ⬝ᵥ T *ᵥ w₁) + (star w₂ ⬝ᵥ T *ᵥ w₂) at h
    rw [← hDecomp] at h
    simpa only [add_comm (star w₁ ⬝ᵥ T *ᵥ w₁)] using h
  have h := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
    m ν Z₁ Z₂ S 1 1 (fun i : a × b => u i.1) (fun i : a × b => v i.2) z w (fun _ => 1) 3
    h₁ h₂ hN₁.le hN₂.le (fun i => hu i.1) (fun i => hv i.2) hCone e he
  have h' : H z = H w₂ + H w₁ := by
    simpa only [H, rotateConfiguration_one, rotateClosedForm_one, Fintype.sum_bool, Complex.one_re, one_mul, w] using h
  change H z = H w₁ + H w₂
  exact h'.trans (add_comm _ _)

end

end Isomerization
