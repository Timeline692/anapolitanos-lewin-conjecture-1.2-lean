import Isomerization.PhysicalLowSchur

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

/-- Uniform control of the reduced quadratic form gives a two-sided energy
estimate with a normalized witness at the true energy. -/
theorem schurEnergyWitness_of_uniform_error {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (C : P →L⋆[ℂ] P →L[ℂ] ℂ) (hPSD : ∀ p, 0 ≤ (C p p).re)
    (hKer : ∃ p : P, p ≠ 0 ∧ ∀ r : P, C r p = 0)
    (effective : P → ℝ) (D E ε : ℝ)
    (hErr : ∀ p : P, ‖p‖ = 1 → |(C p p).re - (D - E + effective p)| ≤ ε) :
    (∀ p : P, ‖p‖ = 1 → E - D ≤ effective p + ε) ∧
      ∃ p : P, ‖p‖ = 1 ∧ effective p ≤ E - D + ε := by
  constructor
  · intro p hp
    have h := (abs_le.mp (hErr p hp)).2
    linarith only [hPSD p, h]
  obtain ⟨p, hp, hK⟩ := hKer
  let t := ((‖p‖⁻¹ : ℝ) : ℂ) • p
  have hPos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hNorm : ‖t‖ = 1 := by
    rw [show t = ((‖p‖⁻¹ : ℝ) : ℂ) • p from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hPos.le), inv_mul_cancel₀ hPos.ne']
  have hZero : C t t = 0 := by
    change C t (((‖p‖⁻¹ : ℝ) : ℂ) • p) = 0
    rw [map_smul, hK t, smul_zero]
  have h := (abs_le.mp (hErr t hNorm)).1
  rw [hZero, Complex.zero_re] at h
  exact ⟨t, hNorm, by linarith only [h]⟩

end Isomerization
