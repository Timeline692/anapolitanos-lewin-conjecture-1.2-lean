import Isomerization.GroundFrozenBilateralQuadrupoleReturn
import Isomerization.GroundFrozenZeroSixthMargin
import Isomerization.GroundIsometricBasisCombination
import Isomerization.CommonKernelOrthogonalCompression

open Metric Set
open scoped BigOperators Matrix Kronecker

noncomputable section
set_option warningAsError true
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 28000000 in
/-- An exterior buffered trial in both dipole kernels joins its
distant entrance to the fixed product-quadrupole reference. -/
theorem joinedIn_groundFrozenDoubleQuadrupoleReference_of_commonKernel
    {n : ℕ} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (C r₀ : ℝ) {L₀ L : ℝ} :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (hN₁ : S.card = m₁.electrons) (hN₂ : n - S.card = m₂.electrons),
      0 < S.card → 0 < n - S.card → 0 ≤ C →
      ∀ (u : I → sobolevGraphClosure S.card) (v : J → sobolevGraphClosure (n - S.card)),
      (∀ i, IsClosedFragmentGroundMinimizer m₁ (Q false) _ (u i)) →
      (∀ j, IsClosedFragmentGroundMinimizer m₂ (Q true) _ (v j)) →
      Orthonormal ℂ (fun i => formEmbedding S.card (u i)) →
      Orthonormal ℂ (fun j => formEmbedding (n - S.card) (v j)) →
      ∀ (ρ : GroundCoefficientMixture I) (τ : GroundCoefficientMixture J),
      (∀ ω : GroundCoefficientMixture I,
        (∀ e ∈ complexNullCone, ∀ d < 2, ω.axialMoment m ν false (Q false) u e d = 0) →
        ∃ e ∈ complexNullCone, ω.axialMoment m ν false (Q false) u e 2 ≠ 0) →
      (∀ ω : GroundCoefficientMixture J,
        (∀ e ∈ complexNullCone, ∀ d < 2, ω.axialMoment m ν true (Q true) v e d = 0) →
        ∃ e ∈ complexNullCone, ω.axialMoment m ν true (Q true) v e 2 ≠ 0) →
      (∀ e ∈ complexNullCone, ∀ d < 2, ρ.axialMoment m ν false (Q false) u e d = 0) →
      (∀ e ∈ complexNullCone, ∀ d < 2, τ.axialMoment m ν true (Q true) v e d = 0) →
      let U (l : I × J) := u l.1
      let W (l : I × J) := v l.2
      ∀ (Disp : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
        (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ (I × J) → ℂ),
      let ZA (A : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₁ A (Q false)
      let ZB (B : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₂ B (Q true)
      let uA (A : Spatial ≃ₗᵢ[ℝ] Spatial) (j : I × J) := rotateClosedForm S.card A (U j)
      let vB (B : Spatial ≃ₗᵢ[ℝ] Spatial) (j : I × J) := rotateClosedForm (n - S.card) B (W j)
      (∀ A B, AssignmentNeutralDispersionModel m ν σ (ZA A) (ZB B) hN₁.le hN₂.le (uA A) (vB B) (Disp A B)) →
      (∀ A B, AssignmentNeutralExpansionBound m ν σ (ZA A) (ZB B) (uA A) (vB B) (Disp A B)
        (fun Y _ _ => groundEnergy m Y) C r₀) →
      r₀ ≤ L →
      ∀ (Y : Spatial → Configuration m),
      (∀ y, L₀ < ‖y‖ → ∀ d, nuclearFragmentConfiguration m (Y y) ν d =
        translate (nuclearFragment m ν d) (twoClusterRelativeCentre y d) (Q d)) →
      ∀ (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m), Continuous F →
      (∀ p d, nuclearFragmentConfiguration m (F p) ν d =
        translate (nuclearFragment m ν d) (twoClusterCentre p.2.1 p.1.val d)
          (rotateConfiguration (nuclearFragment m ν d)
            (twoClusterRotation p.2.2 d).toIsometry (Q d))) →
      ∀ (a : Configuration m) (e : UnitSpatialSphere) (δ T C₂ : ℝ), 0 < δ →
      ∀ (frozen : EuclideanSpace ℂ (I × J)), ‖frozen‖ = 1 →
      let V₁ := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel
        (bodyFrameDipoleCartesianGroundMatrix m ν false (Q false) 1 u))
      let V₂ := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel
        (bodyFrameDipoleCartesianGroundMatrix m ν true (Q true) 1 v))
      (fun j => frozen j) = (V₁ ⊗ₖ V₂) *ᵥ ((V₁ᴴ ⊗ₖ V₂ᴴ) *ᵥ (fun j => frozen j)) →
      let dir (e : UnitSpatialSphere) : {e : Spatial // ‖e‖ = 1} :=
        ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
      (∀ r > T, assignmentNeutralRayleighValue m ν (Q false) (Q true) S U W e.val r
        (fun _ => Disp 1 1 (fun _ => 0) (dir e) frozen) frozen + C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) →
      let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
      (∀ r > T, JoinedIn {Z | groundEnergy m Z < E₀} a (Y (r • e.val))) →
      let lab := thirdAxis
      let P := mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v
        (fun l t => ρ.coefficient l t) (fun l t => τ.coefficient l t) ρ.weight τ.weight 4 lab
      ∀ (pRef : Frames) (rRef : Ici L), 1 ≤ rRef.val → P pRef < 0 → P pRef + C₂ / rRef.val < 0 →
      (∀ r : Ici L, 1 ≤ r.val → ∀ p,
        r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E₀) ≤ P p + C₂ / r.val) →
      JoinedIn {Z | groundEnergy m Z < E₀} a (F (rRef, (lab, pRef))) := by
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ hC u v hu hv hOrth₁ hOrth₂ ρ τ hMax₁ hMax₂ hρ hτ
    U W Disp ZA ZB uA vB hDisp hBounds hL Y hShape F hF hLayout
    a e δ T C₂ hδ frozen hFrozen V₁ V₂ hKernel dir hCap E₀ hAnchor lab P pRef rRef hrRef hNegRef hEndpoint hRefUpper
  let D := Disp 1 1
  have hCap₀ (r : ℝ) (hr : max T 1 < r) :
      assignmentNeutralRayleighValue m ν (Q false) (Q true) S U W e.val r
        (fun _ => D (fun _ => 0) (dir e) frozen) frozen + C * r⁻¹ ^ 7 ≤ 0 :=
    (hCap r ((le_max_left _ _).trans_lt hr)).trans
      (neg_nonpos.mpr (div_nonneg hδ.le (pow_nonneg
        (zero_le_one.trans ((le_max_right _ _).trans hr.le)) _)))
  let A₁ := bodyFrameDipoleCartesianGroundMatrix m ν false (Q false) 1 u
  let A₂ := bodyFrameDipoleCartesianGroundMatrix m ν true (Q true) 1 v
  let uK j := ∑ i, V₁ i j • u i
  let vK j := ∑ i, V₂ i j • v i
  have hGram₁ : V₁ᴴ * V₁ = 1 :=
    submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel A₁)
  have hGram₂ : V₂ᴴ * V₂ = 1 :=
    submoduleOrthonormalBasisMatrix_conjTranspose_mul_self (matrixFamilyCommonKernel A₂)
  have hColumns₁ : ∀ j, A₁ j * V₁ = 0 := matrixFamilyCommonKernel_basisMatrix_mul_eq_zero A₁
  have hColumns₂ : ∀ j, A₂ j * V₂ = 0 := matrixFamilyCommonKernel_basisMatrix_mul_eq_zero A₂
  have huK : ∀ j, IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (uK j) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      m₁ (Q false) u V₁ hGram₁ hu hOrth₁).2
  have hvK : ∀ j, IsClosedFragmentGroundMinimizer m₂ (Q true) (n - S.card) (vK j) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      m₂ (Q true) v V₂ hGram₂ hv hOrth₂).2
  have hD₁ (j : Fin 3) : bodyFrameDipoleCartesianGroundMatrix m ν false (Q false) 1 uK j = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν false (Q false) 1 u uK V₁
      (fun _ => rfl) hn₁ hN₁.le hu huK j, Matrix.mul_assoc, hColumns₁ j, Matrix.mul_zero]
  have hD₂ (j : Fin 3) : bodyFrameDipoleCartesianGroundMatrix m ν true (Q true) 1 vK j = 0 := by
    rw [bodyFrameDipoleCartesianGroundMatrix_basisCombination m ν true (Q true) 1 v vK V₂
      (fun _ => rfl) hn₂ hN₂.le hv hvK j, Matrix.mul_assoc, hColumns₂ j, Matrix.mul_zero]
  let t := (V₁ᴴ ⊗ₖ V₂ᴴ) *ᵥ (fun j => frozen j)
  let ψK := WithLp.toLp 2 t
  have hEmbed : (V₁ ⊗ₖ V₂) *ᵥ t = (fun j => frozen j) := hKernel.symm
  have hψK : ‖ψK‖ = 1 := by
    have h := norm_toLp_kronecker_mulVec_of_isometric V₁ V₂ hGram₁ hGram₂ t
    rw [hEmbed] at h
    exact h.symm.trans hFrozen
  let H (p : Frames) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration m₁ p.1.toIsometry (Q false))
      (rotateConfiguration m₂ p.2.toIsometry (Q true)) S
      (fun j => rotateClosedForm S.card p.1.toIsometry (uK j.1))
      (fun j => rotateClosedForm (n - S.card) p.2.toIsometry (vK j.2))
      t t lab.val d).re
  let Pₐ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration m₁ A (Q false)) (rotateConfiguration m₂ B (Q true)) S
      (fun j => rotateClosedForm S.card A (U j))
      (fun j => rotateClosedForm (n - S.card) B (W j))
      (fun j => frozen j) (fun j => frozen j) e d).re
  let P₀ (e : UnitSpatialSphere) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν (Q false) (Q true) S U W
      (fun j => frozen j) (fun j => frozen j) e.val d).re
  have hTransfer (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (he : ‖e‖ = 1) (d : Fin 6) :=
    bodyFrameMultipoleMatrixCoefficient_real_eq_of_bilateral_basisCombination m ν (Q false) (Q true)
      S A B u v uK vK V₁ V₂ (fun _ => rfl) (fun _ => rfl) hn₁ hn₂ hN₁.le hN₂.le hu hv huK hvK t d e he
  have hFrameEq (p : Frames) (d : Fin 6) : H p d = Pₐ p.1.toIsometry p.2.toIsometry lab.val d := by
    simpa only [H, Pₐ, hEmbed] using hTransfer p.1.toIsometry p.2.toIsometry lab.val (dir lab).property d
  have hVanishing (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {x : Spatial // ‖x‖ = 1})
      (d : Fin 6) (hd : d.val < 4) : Pₐ A B e.val d = 0 := by
    have hZero := bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_axial_matrices
      m ν (Q false) (Q true) S A B uK vK hn₁ hn₂ hN₁.le hN₂.le huK hvK
      d t e.val e.property 2 2 hd
      (fun x _ j hj => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
        m ν false (Q false) uK hn₁ hN₁ huK hD₁ x j hj)
      (fun x _ j hj => bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
        m ν true (Q true) vK hn₂ hN₂ hvK hD₂ x j hj)
    simpa only [Pₐ, hEmbed] using (hTransfer A B e.val e.property d).symm.trans hZero
  have h₂ : P₀ e 2 = 0 := by
    simpa only [P₀, Pₐ, rotateConfiguration_one, rotateClosedForm_one] using
      hVanishing 1 1 (dir e) 2 (by decide)
  have h₃ : P₀ e 3 = 0 := by
    simpa only [P₀, Pₐ, rotateConfiguration_one, rotateClosedForm_one] using
      hVanishing 1 1 (dir e) 3 (by decide)
  have hQuartic : P₀ e 4 ≤ 0 := by
    have h := neutralRayleighCoefficient_nonpositive_of_exterior_trial m ν (Q false) (Q true)
      S U W e.val frozen (D (fun _ => 0) (dir e) frozen) C (max T 1) 2 (fun j hj => by
        fin_cases j
        · change neutralRayleighCoefficient m ν (Q false) (Q true) S U W e.val frozen
            (D (fun _ => 0) (dir e) frozen) 0 = 0
          simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide,
            if_false, sub_zero] using h₂
        · change neutralRayleighCoefficient m ν (Q false) (Q true) S U W e.val frozen
            (D (fun _ => 0) (dir e) frozen) 1 = 0
          simpa only [neutralRayleighCoefficient, show (1 : Fin 4) ≠ 3 by decide,
            if_false, sub_zero] using h₃
        · exact (lt_irrefl _ hj).elim
        · exact ((by decide : ¬ (3 : Fin 4) < 2) hj).elim)
      (fun r hr => hCap₀ r hr)
    simpa only [neutralRayleighCoefficient, show (2 : Fin 4) ≠ 3 by decide,
      if_false, sub_zero] using h
  obtain ⟨A, hA⟩ := axis_surjective e lab
  have hAxis : A.toIsometry e.val = lab.val := congrArg Subtype.val hA
  have hAligned : H (A, A) 4 = P₀ e 4 := by
    rw [hFrameEq]
    have h := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν (Q false) (Q true) S
      1 1 A.toIsometry U W (fun j => frozen j) (fun j => frozen j) e.val 4
    simpa only [Pₐ, P₀, mul_one, hAxis, rotateConfiguration_one, rotateClosedForm_one] using congrArg Complex.re h
  have hCase : H (A, A) 4 < 0 ∨
      ∃ (margin : Frames → ℝ) (C₆ : ℝ), Continuous margin ∧ H (A, A) 4 = 0 ∧ margin (A, A) < 0 ∧
        ∀ r : Ici L, 1 ≤ r.val → ∀ p,
          r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E₀) ≤
            r.val * H p 4 + margin p + C₆ / r.val := by
    rcases lt_or_eq_of_le hQuartic with hNeg | hZero
    · exact Or.inl (hAligned.trans_lt hNeg)
    · obtain ⟨margin, hContinuous, hMargin, hSixth⟩ :=
        exists_continuous_groundProduct_scaled_sixth_upper_rigid m ν σ Q C r₀ hN₁.le hN₂.le hn₁ hn₂
          U W (fun j => hu j.1) (fun j => hv j.2) Disp hDisp hBounds (dir lab) frozen hFrozen
          (fun A B => ⟨hVanishing A.toIsometry B.toIsometry (dir lab) 2 (by decide),
            hVanishing A.toIsometry B.toIsometry (dir lab) 3 (by decide)⟩)
      have hBuffer := groundRotated_sixthMargin_le_neg_of_frozen_lower_zero m ν σ (Q false) (Q true)
        C T δ hN₁.le hN₂.le U W Disp hDisp A.toIsometry (dir e) (dir lab) hAxis
        frozen h₂ h₃ hZero hCap
      refine Or.inr ⟨margin, C, hContinuous, hAligned.trans hZero, ?_, fun r _ p => ?_⟩
      · rw [hMargin]
        exact hBuffer.trans_lt (neg_lt_zero.mpr hδ)
      · let c := twoClusterCentre lab r.val
        have hc : c true - c false = r.val • (dir lab).val := by simp [c, dir, twoClusterCentre]
        rw [hFrameEq]
        exact hSixth p.1 p.2 (F (r, (lab, p))) c r.val (hL.trans r.property) hc
          (hLayout (r, (lab, p)) false) (hLayout (r, (lab, p)) true)
  exact joinedIn_groundFrozenMixedQuadrupoleReference_of_maximal_orders
    m ν σ Q C r₀ hN₁ hN₂ hn₁ hn₂ hC u v uK vK V₁ V₂ hu hv huK hvK hGram₁ hGram₂
    (fun _ => rfl) (fun _ => rfl) hColumns₁ hColumns₂ ρ τ hMax₁ hMax₂ hρ hτ
    (fun A B => ⟨Disp A B, hDisp A B, hBounds A B⟩) hL
    Y hShape F hF hLayout ψK hψK C₂ T a e A hA pRef hAnchor
    rRef hrRef hNegRef hEndpoint hRefUpper hCase

end Isomerization
