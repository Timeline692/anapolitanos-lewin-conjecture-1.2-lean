import Isomerization.GroundBilateralBasisCoulombCompression
import Isomerization.GroundBilateralLowerMomentCancellation
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundMultipoleNegativeNormalization

open Metric
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 11500 in
set_option maxHeartbeats 12000000 in
/-- A negative cubic trial on two compressed ground families lifts to a
normalized ambient trial. A vanishing dipole on either compressed factor
makes its quadratic diagonal vanish in every pair of rigid frames. -/
theorem exists_ambient_cubicTrial_of_bilateralCompression_and_either_zero_dipole
    {n : ℕ} {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (uK : k → sobolevGraphClosure S.card) (vK : l → sobolevGraphClosure (n - S.card))
    (W : Matrix i k ℂ) (X : Matrix j l ℂ)
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ t, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u t))
    (hv : ∀ t, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v t))
    (huK : ∀ t, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (uK t))
    (hvK : ∀ t, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (vK t))
    (hWgram : Wᴴ * W = 1) (hXgram : Xᴴ * X = 1)
    (hW : ∀ t, uK t = ∑ p, W p t • u p) (hX : ∀ t, vK t = ∑ p, X p t • v p)
    (hDip : (∀ d, bodyFrameDipoleCartesianGroundMatrix m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) uK d = 0) ∨
      (∀ d, bodyFrameDipoleCartesianGroundMatrix m ν true Z₂
        (LinearIsometryEquiv.refl ℝ Spatial) vK d = 0))
    (w : k × l → ℂ) (e : UnitSpatialSphere)
    (hNeg : (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
      (fun t : k × l => uK t.1) (fun t : k × l => vK t.2) w w e.val 3).re < 0) :
    ∃ ψA : EuclideanSpace ℂ (i × j), ‖ψA‖ = 1 ∧
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
        (fun t : i × j => u t.1) (fun t : i × j => v t.2) (fun t => ψA t) (fun t => ψA t) e.val 3).re < 0 ∧
      ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e' : {x : Spatial // ‖x‖ = 1}) (d : Fin 4), d < 1 →
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) A Z₁)
          (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
          (fun t : i × j => rotateClosedForm S.card A (u t.1))
          (fun t : i × j => rotateClosedForm (n - S.card) B (v t.2))
          (fun t => ψA t) (fun t => ψA t) e'.val d.succ.succ).re = 0 := by
  obtain ⟨ψ, hψ, hNegψ⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
    (fun t : k × l => uK t.1) (fun t : k × l => vK t.2) w e.val 3 hNeg
  let ψA : EuclideanSpace ℂ (i × j) := WithLp.toLp 2 ((W ⊗ₖ X) *ᵥ (fun t => ψ t))
  have hψA : ‖ψA‖ = 1 := (norm_toLp_kronecker_mulVec_of_isometric W X hWgram hXgram (fun t => ψ t)).trans hψ
  have hTransfer (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Spatial) (hx : ‖x‖ = 1) (d : Fin 6) :=
    bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination
      m ν Z₁ Z₂ S A B u v uK vK W X hW hX hn₁ hn₂ hN₁.le hN₂.le hu hv huK hvK (fun t => ψ t) d x hx
  refine ⟨ψA, hψA, ?_, ?_⟩
  · have h := hTransfer 1 1 e.val (mem_sphere_zero_iff_norm.mp e.property) 3
    simp only [rotateConfiguration_one, rotateClosedForm_one] at h
    exact h.symm.trans_lt hNegψ
  · intro A B e' d hd
    have hDegree : d = 0 := by
      apply Fin.ext
      have hLt : d.val < 1 := hd
      omega
    subst d
    apply (hTransfer A B e'.val e'.property 2).symm.trans
    rcases hDip with hD | hD
    · exact bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_axial_matrices
        m ν Z₁ Z₂ S A B uK vK hn₁ hn₂ hN₁.le hN₂.le huK hvK 2
        (fun t => ψ t) e'.val e'.property 2 1 (by decide)
        (fun x _ d hd => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
          m ν false Z₁ uK hn₁ hN₁ huK hD x d hd)
        (fun x _ d hd => by
          obtain rfl : d = 0 := by omega
          exact bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν true Z₂ _ x vK hN₂)
    · exact bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_right_dipoleKernel
        m ν Z₁ Z₂ S A B uK vK hn₁ hn₂ hN₁ hN₂.le huK hvK (fun t => ψ t) e'.val e'.property
        (fun x _ d hd => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
          m ν true Z₂ vK hn₂ hN₂ hvK hD x d hd)

end Isomerization
