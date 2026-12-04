import Isomerization.GroundCubicCapBlockDecomposition
import Isomerization.GroundRectangularCapCompression

open Metric Set MvPolynomial Matrix
open scoped BigOperators Matrix Kronecker InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 11000 in
set_option maxHeartbeats 15000000 in
/-- On a cubic cap with no negative direction in either mixed block,
the frozen cap sign forces each mixed block to annihilate its own
coefficient vector in the exact pure dipole–quadrupole cone factor. -/
theorem groundCubic_cap_mixed_commonKernel_blocks_annihilate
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
    let U := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    let W := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)
    let X := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel B)ᗮ
    let F₁ := U ⊗ₖ X
    let F₂ := V ⊗ₖ W
    let z₁ := (Uᴴ ⊗ₖ Xᴴ) *ᵥ z
    let z₂ := (Vᴴ ⊗ₖ Wᴴ) *ᵥ z
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun p : a × b => u p.1) (fun p : a × b => v p.2)
        w w e.val 3).re
    (Vᴴ ⊗ₖ Xᴴ) *ᵥ z = 0 →
    (∀ e ∈ O, H e z ≤ 0) →
    (∀ e ∈ O, ∀ w, 0 ≤ H e (F₁ *ᵥ w)) →
    (∀ e ∈ O, ∀ w, 0 ≤ H e (F₂ *ᵥ w)) →
    ∀ e ∈ complexNullCone,
      let A₁ := ∑ i, e i • A i
      let B₁ := ∑ i, e i • B i
      let A₂ := bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u
      let B₂ := bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 2 v
      ((Uᴴ * A₂ * U) ⊗ₖ (Xᴴ * B₁ * X)) *ᵥ z₁ = 0 ∧
      ((Vᴴ * A₁ * V) ⊗ₖ (Wᴴ * B₂ * W)) *ᵥ z₂ = 0 := by
  intro A B U V W X F₁ F₂ z₁ z₂ H hHH hf hPos₁ hPos₂
  let f (p : a × b) := u p.1
  let g (p : a × b) := v p.2
  let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 f g 3
  have hSum (e : UnitSpatialSphere) : H e z = H e (F₁ *ᵥ z₁) + H e (F₂ *ᵥ z₂) :=
    groundCubic_real_eq_sum_of_mixed_commonKernel_blocks m ν Z₁ Z₂ S u v
      h₁ h₂ hN₁ hN₂ hu hv z e.val (mem_sphere_zero_iff_norm.mp e.property) hHH
  have hFrozen₁ (e : UnitSpatialSphere) (he : e ∈ O) : H e (F₁ *ᵥ z₁) ≤ 0 :=
    (le_add_of_nonneg_right (hPos₂ e he z₂)).trans ((hSum e).symm.trans_le (hf e he))
  have hFrozen₂ (e : UnitSpatialSphere) (he : e ∈ O) : H e (F₂ *ᵥ z₂) ≤ 0 :=
    (le_add_of_nonneg_left (hPos₁ e he z₁)).trans ((hSum e).symm.trans_le (hf e he))
  have hKill₁ (e : Fin 3 → ℂ) : (F₁ᴴ * K.map (eval e) * F₁) *ᵥ z₁ = 0 :=
    bodyFrameGroundComplexCoulombMatrix_rectangularCompression_kills_of_cap m ν Z₁ Z₂ S f g
      h₁ h₂ hN₁.le hN₂.le (fun p => hu p.1) (fun p => hv p.2) 3 F₁ hO hOne z₁ hPos₁ hFrozen₁ e
  have hKill₂ (e : Fin 3 → ℂ) : (F₂ᴴ * K.map (eval e) * F₂) *ᵥ z₂ = 0 :=
    bodyFrameGroundComplexCoulombMatrix_rectangularCompression_kills_of_cap m ν Z₁ Z₂ S f g
      h₁ h₂ hN₁.le hN₂.le (fun p => hu p.1) (fun p => hv p.2) 3 F₂ hO hOne z₂ hPos₂ hFrozen₂ e
  intro e he A₁ B₁ A₂ B₂
  have hA := bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν false Z₁ 1 u
  have hB := bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ 1 v
  have hK : K.map (eval e) = (15 / 2 : ℂ) • (A₁ ⊗ₖ B₂) + (-15 / 2 : ℂ) • (A₂ ⊗ₖ B₁) :=
    eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks
      m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv e he
  obtain ⟨_, _, _, _, hBlock₁, hBlock₂⟩ := matrixFamilyCommonKernel_cubic_tensor_block_restrictions
    A B hA hB A₂ B₂ e (15 / 2) (-15 / 2)
  have hT₁ : F₁ᴴ * K.map (eval e) * F₁ = (-15 / 2 : ℂ) • ((Uᴴ * A₂ * U) ⊗ₖ (Xᴴ * B₁ * X)) := by
    rw [hK]
    exact hBlock₁
  have hT₂ : F₂ᴴ * K.map (eval e) * F₂ = (15 / 2 : ℂ) • ((Vᴴ * A₁ * V) ⊗ₖ (Wᴴ * B₂ * W)) := by
    rw [hK]
    exact hBlock₂
  have hJ₁ := hKill₁ e
  have hJ₂ := hKill₂ e
  rw [hT₁, Matrix.smul_mulVec] at hJ₁
  rw [hT₂, Matrix.smul_mulVec] at hJ₂
  exact ⟨(smul_eq_zero.mp hJ₁).resolve_left (by norm_num),
    (smul_eq_zero.mp hJ₂).resolve_left (by norm_num)⟩

end Isomerization
