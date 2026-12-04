import Isomerization.GroundNeutralExteriorPermanent
import Isomerization.GroundHarmonicDispersionField

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1500000 in
/-- The exact oriented neutral Rayleigh expression, including the seventh-order
error, agrees with the exterior trial once the dispersion field is evaluated. -/
theorem assignmentNeutralRayleigh_with_error_eq_bufferedExteriorTrial
    {n : ℕ} {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : PiLp 2 (fun _ : ι => ℂ))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Z : Spatial → H) {e : Spatial} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (C : ℝ) (dispersion : PiLp 2 (fun _ : ι => ℂ) → ℂ)
    (hDisp : (dispersion z).re = r ^ (6 : ℕ) * ‖Z (r • e)‖ ^ 2) :
    let ZA := rotateConfiguration (nuclearFragment m ν false) A Z₁
    let ZB := rotateConfiguration (nuclearFragment m ν true) B Z₂
    let uA (i : ι) := rotateClosedForm S.card A (u i)
    let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
    assignmentNeutralRayleighValue m ν ZA ZB S uA vB e r dispersion z + C * r⁻¹ ^ 7 =
      bufferedExteriorTrial (bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z) Z C 0 (r • e) := by
  intro ZA ZB uA vB
  have hNorm : ‖r • e‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hCoeff : (dispersion z).re / r ^ (6 : ℕ) = ‖Z (r • e)‖ ^ 2 := by
    rw [hDisp, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
  change assignmentNeutralRayleighValue m ν ZA ZB S uA vB e r (fun _ => dispersion z) z +
    C * r⁻¹ ^ 7 = _
  rw [assignmentNeutralRayleigh_with_error_eq_exteriorPermanent m ν Z₁ Z₂ S A B u v z
    hn₁ hn₂ h₁ h₂ hu hv he hr C (dispersion z), bufferedExteriorTrial_apply, hNorm, hCoeff,
    zero_div, add_zero]

end Isomerization
