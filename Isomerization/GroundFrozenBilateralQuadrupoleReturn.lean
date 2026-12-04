import Isomerization.GroundBilateralBasisCoulombCompression
import Isomerization.GroundBilateralLowerMomentCancellation
import Isomerization.GroundCompressedDipoleEntry
import Isomerization.GroundFixedLeadingUniformUpper
import Isomerization.GroundFrozenMixedQuadrupoleEnergyReturn
import Isomerization.GroundMaximalMomentPositiveTests

open Metric Set
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
/-- At maximal orders two and two, a frozen trial on the two dipole kernels
returns to the prescribed physical mixed reference from a negative quartic
angle or from a zero with a uniform buffered sixth-order exit. -/
theorem joinedIn_groundFrozenMixedQuadrupoleReference_of_maximal_orders
    {n : ℕ} {i j k l : Type*} [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z : ∀ d, Configuration (nuclearFragment m ν d)) (C r₀ : ℝ) {L₀ L : ℝ} :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (hN₁ : S.card = m₁.electrons) (hN₂ : n - S.card = m₂.electrons),
      0 < S.card → 0 < n - S.card → 0 ≤ C →
      ∀ (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
        (uK : k → sobolevGraphClosure S.card) (vK : l → sobolevGraphClosure (n - S.card))
        (W : Matrix i k ℂ) (X : Matrix j l ℂ),
        (∀ t, IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u t)) →
        (∀ t, IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v t)) →
        (∀ t, IsClosedFragmentGroundMinimizer m₁ (Z false) _ (uK t)) →
        (∀ t, IsClosedFragmentGroundMinimizer m₂ (Z true) _ (vK t)) →
        Wᴴ * W = 1 → Xᴴ * X = 1 →
        (∀ t, uK t = ∑ s, W s t • u s) → (∀ t, vK t = ∑ s, X s t • v s) →
        (∀ t, bodyFrameDipoleCartesianGroundMatrix m ν false (Z false) (LinearIsometryEquiv.refl ℝ Spatial)
          u t * W = 0) →
        (∀ t, bodyFrameDipoleCartesianGroundMatrix m ν true (Z true) (LinearIsometryEquiv.refl ℝ Spatial)
          v t * X = 0) →
        ∀ (ρ : GroundCoefficientMixture i) (τ : GroundCoefficientMixture j),
          (∀ μ : GroundCoefficientMixture i,
            (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν false (Z false) u e d = 0) →
            ∃ e ∈ complexNullCone, μ.axialMoment m ν false (Z false) u e 2 ≠ 0) →
          (∀ μ : GroundCoefficientMixture j,
            (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν true (Z true) v e d = 0) →
            ∃ e ∈ complexNullCone, μ.axialMoment m ν true (Z true) v e 2 ≠ 0) →
          (∀ e ∈ complexNullCone, ∀ d < 2, ρ.axialMoment m ν false (Z false) u e d = 0) →
          (∀ e ∈ complexNullCone, ∀ d < 2, τ.axialMoment m ν true (Z true) v e d = 0) →
          (∀ A B : Spatial ≃ₗᵢ[ℝ] Spatial,
            let ZA := rotateConfiguration m₁ A (Z false)
            let ZB := rotateConfiguration m₂ B (Z true)
            let uA (p : i × j) := rotateClosedForm S.card A (u p.1)
            let vB (p : i × j) := rotateClosedForm (n - S.card) B (v p.2)
            ∃ D, AssignmentNeutralDispersionModel m ν σ ZA ZB hN₁.le hN₂.le uA vB D ∧
              AssignmentNeutralExpansionBound m ν σ ZA ZB uA vB D (fun Q _ _ => groundEnergy m Q) C r₀) →
          r₀ ≤ L →
          ∀ (Y : Spatial → Configuration m),
            (∀ y, L₀ < ‖y‖ → ∀ d, nuclearFragmentConfiguration m (Y y) ν d =
              translate (nuclearFragment m ν d) (twoClusterRelativeCentre y d) (Z d)) →
            ∀ (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m), Continuous F →
              (∀ p d, nuclearFragmentConfiguration m (F p) ν d =
                translate (nuclearFragment m ν d) (twoClusterCentre p.2.1 p.1.val d)
                  (rotateConfiguration (nuclearFragment m ν d)
                    (twoClusterRotation p.2.2 d).toIsometry (Z d))) →
              ∀ (ψ : EuclideanSpace ℂ (k × l)), ‖ψ‖ = 1 →
                let E := fullProductGroundEnergy m₁ (Z false) m₂ (Z true) S
                let H (U : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
                  (rotateConfiguration m₁ U.1.toIsometry (Z false))
                  (rotateConfiguration m₂ U.2.toIsometry (Z true)) S
                  (fun t : k × l => rotateClosedForm S.card U.1.toIsometry (uK t.1))
                  (fun t : k × l => rotateClosedForm (n - S.card) U.2.toIsometry (vK t.2))
                  (fun t => ψ t) (fun t => ψ t) thirdAxis.val 4).re
                let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S u v
                  (fun q t => ρ.coefficient q t) (fun q t => τ.coefficient q t) ρ.weight τ.weight 4 thirdAxis
                ∀ (C₂ T : ℝ) (a₀ : Configuration m) (e₀ : UnitSpatialSphere) (V : SpatialSO3),
                  axis e₀ V = thirdAxis → ∀ (U₁ : Frames),
                  (∀ r > T, JoinedIn {Q | groundEnergy m Q < E} a₀ (Y (r • e₀.val))) →
                  ∀ (rRef : Ici L), 1 ≤ rRef.val → P U₁ < 0 → P U₁ + C₂ / rRef.val < 0 →
                  (∀ r : Ici L, 1 ≤ r.val → ∀ U,
                    r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (thirdAxis, U))) - E) ≤ P U + C₂ / r.val) →
                  (H (V, V) < 0 ∨
                    ∃ (margin : Frames → ℝ) (C₆ : ℝ), Continuous margin ∧ H (V, V) = 0 ∧ margin (V, V) < 0 ∧
                      ∀ r : Ici L, 1 ≤ r.val → ∀ U,
                        r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (thirdAxis, U))) - E) ≤
                          r.val * H U + margin U + C₆ / r.val) →
                  JoinedIn {Q | groundEnergy m Q < E} a₀ (F (rRef, (thirdAxis, U₁))) := by
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ hC u v uK vK W X hu hv huK hvK hWgram hXgram hW hX hDip₁ hDip₂
    ρ τ hMax₁ hMax₂ hLow₁ hLow₂ hExpansion hL Y hShape F hF hLayout ψ hψ E H P
    C₂ T a₀ e₀ V hV U₁ hAnchor rRef hrRef hRef hEndRef hBound₂ hCase
  have hD₁ (d : Fin 3) :
      bodyFrameDipoleCartesianGroundMatrix m ν false (Z false) (LinearIsometryEquiv.refl ℝ Spatial) uK d = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν false (Z false) _ u uK W hW
      hn₁ hN₁.le hu huK d, Matrix.mul_assoc, hDip₁, Matrix.mul_zero]
  have hD₂ (d : Fin 3) :
      bodyFrameDipoleCartesianGroundMatrix m ν true (Z true) (LinearIsometryEquiv.refl ℝ Spatial) vK d = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν true (Z true) _ v vK X hX
      hn₂ hN₂.le hv hvK d, Matrix.mul_assoc, hDip₂, Matrix.mul_zero]
  have hρ (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) := hLow₁ e he 1 (by decide : 1 < 2)
  have hτ (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) := hLow₂ e he 1 (by decide : 1 < 2)
  obtain ⟨Ltest, hP₁, hMean₁⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two
    m ν false (Z false) u hn₁ hN₁ hu uK W hWgram hW hDip₁ hMax₁ ρ hρ
  obtain ⟨Rtest, hP₂, hMean₂⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two
    m ν true (Z true) v hn₂ hN₂ hv vK X hXgram hX hDip₂ hMax₂ τ hτ
  have hMeanDip₁ := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν false (Z false) hn₁ hN₁.le u hu
    ρ.weight (fun q t => ρ.coefficient q t) hρ
  have hMeanDip₂ := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν true (Z true) hn₂ hN₂.le v hv
    τ.weight (fun q t => τ.coefficient q t) hτ
  have hEntryDip₁ := bodyFrameCompressedDipolesZero_of_cartesianGroundMatrix_eq_zero
    m ν false (Z false) uK hn₁ hN₁.le huK hD₁ (Prod.fst : k × l → k) (fun t => ψ t) (fun t => ψ t)
  have hEntryDip₂ := bodyFrameCompressedDipolesZero_of_cartesianGroundMatrix_eq_zero
    m ν true (Z true) vK hn₂ hN₂.le hvK hD₂ (Prod.snd : k × l → l) 1 1
  have hψne : (fun t => ψ t) ≠ 0 := by
    intro h
    have hZero : ψ = 0 := (WithLp.equiv 2 _).injective h
    exact zero_ne_one (by simpa only [hZero, norm_zero] using hψ)
  let ψA : EuclideanSpace ℂ (i × j) := WithLp.toLp 2 ((W ⊗ₖ X) *ᵥ (fun t => ψ t))
  have hψA : ‖ψA‖ = 1 := (norm_toLp_kronecker_mulVec_of_isometric W X hWgram hXgram (fun t => ψ t)).trans hψ
  let ambient (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν (rotateConfiguration m₁ A (Z false))
      (rotateConfiguration m₂ B (Z true)) S
      (fun t : i × j => rotateClosedForm S.card A (u t.1))
      (fun t : i × j => rotateClosedForm (n - S.card) B (v t.2))
      (fun t => ψA t) (fun t => ψA t) e d).re
  have hTransfer (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (he : ‖e‖ = 1) (d : Fin 6) :=
    bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination
      m ν (Z false) (Z true) S A B u v uK vK W X hW hX hn₁ hn₂ hN₁.le hN₂.le hu hv huK hvK
      (fun t => ψ t) d e he
  have hVanishing (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {x : Spatial // ‖x‖ = 1})
      (d : Fin 4) (hd : d < 2) : ambient A B e.val d.succ.succ = 0 := by
    have hLt : d.val < 2 := hd
    have hZero := bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_axial_matrices
      m ν (Z false) (Z true) S A B uK vK hn₁ hn₂ hN₁.le hN₂.le huK hvK
      d.succ.succ (fun t => ψ t) e.val e.property 2 2 (by change d.val + 1 + 1 < 2 + 2; omega)
      (fun x _ t ht => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
        m ν false (Z false) uK hn₁ hN₁ huK hD₁ x t ht)
      (fun x _ t ht => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
        m ν true (Z true) vK hn₂ hN₂ hvK hD₂ x t ht)
    exact (hTransfer A B e.val e.property d.succ.succ).symm.trans hZero
  obtain ⟨C₁, _, hUpper⟩ := exists_fixed_groundProduct_leading_upper_rigid_uniform m ν σ Z C r₀
    hN₁ hN₂ hn₁ hn₂ hC (fun t : i × j => u t.1) (fun t : i × j => v t.2)
    (fun t => hu t.1) (fun t => hv t.2) hExpansion
  have hBound₁ (r : Ici L) (_ : 1 ≤ r.val) (p : Frames) :
      r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (thirdAxis, p))) - E) ≤ H p + C₁ / r.val := by
    let c := twoClusterCentre thirdAxis r.val
    let e : {e : Spatial // ‖e‖ = 1} := ⟨thirdAxis.val, mem_sphere_zero_iff_norm.mp thirdAxis.property⟩
    have hc : c true - c false = r.val • e.val := by simp [c, twoClusterCentre, e]
    have h := hUpper ψA hψA (2 : Fin 4) hVanishing
      p.1.toIsometry p.2.toIsometry e (F (r, (thirdAxis, p))) c r.val (hL.trans r.property) hc
      (hLayout (r, (thirdAxis, p)) false) (hLayout (r, (thirdAxis, p)) true)
    have hEq : H p = ambient p.1.toIsometry p.2.toIsometry thirdAxis.val 4 :=
      hTransfer p.1.toIsometry p.2.toIsometry thirdAxis.val e.property 4
    change _ ≤ ambient p.1.toIsometry p.2.toIsometry thirdAxis.val 4 + C₁ / r.val at h
    rwa [← hEq] at h
  exact joinedIn_groundFrozenMixedQuadrupoleReference_of_positive_tests
    m ν Z S uK vK (fun t => ψ t) hψne Ltest Rtest u v
    (fun q t => ρ.coefficient q t) (fun q t => τ.coefficient q t) ρ.weight τ.weight
    hn₁ hn₂ hN₁ hN₂ huK hvK hu hv hP₁ hP₂ hEntryDip₁ hEntryDip₂ hMeanDip₁ hMeanDip₂ hMean₁ hMean₂
    Y hShape F hF hLayout E C₁ C₂ T a₀ e₀ V hV U₁ hAnchor rRef hrRef hRef hEndRef hBound₁ hBound₂ hCase

end Isomerization
