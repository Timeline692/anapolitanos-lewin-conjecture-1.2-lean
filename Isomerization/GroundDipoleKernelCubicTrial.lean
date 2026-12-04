import Isomerization.GroundCompressedLowerMomentCancellation
import Isomerization.GroundLeftBasisCoulombCompression
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open Metric
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 11500 in
set_option maxHeartbeats 10000000 in
/-- A normalized negative cubic trial in the dipole kernel embeds into the
ambient ground-product family, with its quadratic diagonal zero in all frames. -/
theorem exists_ambient_cubicTrial_of_dipoleKernel
    {n : ℕ} {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    [DecidableEq i] [DecidableEq j] [DecidableEq k]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n))
    (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (uK : k → sobolevGraphClosure S.card) (W : Matrix i k ℂ)
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u l))
    (hv : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v l))
    (huK : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (uK l))
    (hW : Wᴴ * W = 1) (hFamily : ∀ l, uK l = ∑ b, W b l • u b)
    (hDipole : ∀ l, bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u l * W = 0)
    (ψ : EuclideanSpace ℂ (k × j)) (hψ : ‖ψ‖ = 1) (e : UnitSpatialSphere)
    (hNeg : (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
      (fun l : k × j => uK l.1) (fun l : k × j => v l.2) (fun l => ψ l) (fun l => ψ l) e.val 3).re < 0) :
    ∃ ψA : EuclideanSpace ℂ (i × j), ‖ψA‖ = 1 ∧
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S
        (fun l : i × j => u l.1) (fun l : i × j => v l.2) (fun l => ψA l) (fun l => ψA l) e.val 3).re < 0 ∧
      ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e' : {x : Spatial // ‖x‖ = 1}) (d : Fin 4), d < 1 →
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) A Z₁)
          (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
          (fun l : i × j => rotateClosedForm S.card A (u l.1))
          (fun l : i × j => rotateClosedForm (n - S.card) B (v l.2))
          (fun l => ψA l) (fun l => ψA l) e'.val d.succ.succ).re = 0 := by
  let ψA : EuclideanSpace ℂ (i × j) := WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix j j ℂ)) *ᵥ (fun l => ψ l))
  have hψA : ‖ψA‖ = 1 := (norm_toLp_leftKronecker_mulVec W hW (fun l => ψ l)).trans hψ
  have hTransfer (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Spatial) (hx : ‖x‖ = 1) (d : Fin 6) :=
    bodyFrameMultipoleMatrixCoefficient_real_eq_of_left_basisCombination
      m ν Z₁ Z₂ S A B u uK v W hFamily hn₁ hn₂ hN₁.le hN₂.le hu huK hv (fun l => ψ l) d x hx
  refine ⟨ψA, hψA, ?_, ?_⟩
  · have h := hTransfer 1 1 e.val (mem_sphere_zero_iff_norm.mp e.property) 3
    simp only [rotateConfiguration_one, rotateClosedForm_one] at h
    exact h.symm.trans_lt hNeg
  · intro A B e' d hd
    have hDegree : d = 0 := by
      apply Fin.ext
      have hLt : d.val < 1 := hd
      omega
    subst d
    have hZero := bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices
      m ν Z₁ Z₂ S A B uK v hn₁ hn₂ hN₁.le hN₂ huK hv 2 (fun l => ψ l) e'.val e'.property
      (fun x _ d hd => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_dipoleKernel
        m ν false Z₁ u uK W hn₁ hN₁ hu huK hFamily hDipole (LinearIsometryEquiv.refl ℝ Spatial) x d hd)
    exact (hTransfer A B e'.val e'.property 2).symm.trans hZero

end Isomerization
