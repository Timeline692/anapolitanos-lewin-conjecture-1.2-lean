import Isomerization.GroundRotatedSixthProfile
import Isomerization.GroundDispersionCommonRotation
import Isomerization.GroundQuinticCoefficientCovariance
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

noncomputable section
set_option warningAsError true
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 11500000 in
/-- At a frozen zero of the quartic term the actual sixth-order buffer
survives the simultaneous rotation of the fragments and separation axis. -/
theorem groundRotated_sixthMargin_le_neg_of_frozen_lower_zero
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (C T δ : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (h₁ : S.card ≤ m₁.electrons) (h₂ : n - S.card ≤ m₂.electrons)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (D : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
        (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ ι → ℂ),
    let ZA (A : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₁ A Z₁
    let ZB (B : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₂ B Z₂
    let uA (A : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm S.card A (u i)
    let vB (B : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm (n - S.card) B (v i)
    (∀ A B, AssignmentNeutralDispersionModel m ν σ (ZA A) (ZB B) h₁ h₂ (uA A) (vB B) (D A B)) →
    ∀ (V : Spatial ≃ₗᵢ[ℝ] Spatial) (e f : {e : Spatial // ‖e‖ = 1}), V e.val = f.val →
    ∀ (ψ : EuclideanSpace ℂ ι),
    let P (k : Fin 6) := (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
      (fun i => ψ i) (fun i => ψ i) e.val k).re
    P 2 = 0 → P 3 = 0 → P 4 = 0 →
    (∀ r > T, assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r
      (fun _ => D 1 1 (fun _ => 0) e ψ) ψ + C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) →
    (bodyFrameMultipoleMatrixCoefficient m ν (ZA V) (ZB V) S (uA V) (vB V)
      (fun i => ψ i) (fun i => ψ i) f.val 5).re - (D V V (fun _ => 0) f ψ).re ≤ -δ := by
  intro S m₁ m₂ h₁ h₂ u v D ZA ZB uA vB hD V e f hAxis ψ P hp₂ hp₃ hp₄ hCap
  let d := D 1 1 (fun _ => 0) e ψ
  have hLow (j : Fin 4) (hj : j < 3) :
      neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val ψ d j = 0 := by
    fin_cases j
    · change neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val ψ d 0 = 0
      simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using hp₂
    · change neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val ψ d 1 = 0
      simpa only [neutralRayleighCoefficient, show (1 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using hp₃
    · change neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val ψ d 2 = 0
      simpa only [neutralRayleighCoefficient, show (2 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using hp₄
    · exact (lt_irrefl _ hj).elim
  have h := neutralRayleighCoefficient_sixth_le_neg_of_buffered_lower_zero
    m ν Z₁ Z₂ S u v e.val ψ d C T δ hLow hCap
  have hDrot := assignmentNeutralDispersion_commonRotation_from_identity
    (m := m) (ν := ν) (σ := σ) (Z₁ := Z₁) (Z₂ := Z₂) (h₁ := h₁) (h₂ := h₂) (u := u) (v := v)
    D hD V e f hAxis (fun _ => 0) (fun _ => 0) ψ
  have hProt := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S
    1 1 V u v (fun i => ψ i) (fun i => ψ i) e.val 5
  simp only [mul_one, hAxis, rotateConfiguration_one, rotateClosedForm_one] at hProt
  change (bodyFrameMultipoleMatrixCoefficient m ν (ZA V) (ZB V) S (uA V) (vB V)
    (fun i => ψ i) (fun i => ψ i) f.val 5).re - (D V V (fun _ => 0) f ψ).re ≤ -δ
  rw [hProt, hDrot]
  simpa only [neutralRayleighCoefficient, if_pos rfl, d] using h

end Isomerization
