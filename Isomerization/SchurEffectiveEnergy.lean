import Isomerization.SchurEnergyWitness
import Isomerization.DipoleSchurError

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

/-- At the true threshold, separate estimates for the low block and
the high-space correction combine without any hypothesis on the sign
or multiplicity of the lowest effective energy. -/
theorem schur_threshold_abs_sub_effective_min_le
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (C : P →L⋆[ℂ] P →L[ℂ] ℂ)
    (hPSD : ∀ p, 0 ≤ (C p p).re)
    (hKer : ∃ p : P, p ≠ 0 ∧ ∀ q : P, C q p = 0)
    (low correction lowModel correctionModel : P → ℂ)
    (E E₀ : ℝ) {r A B : ℝ}
    (hSchur : ∀ p : P, ‖p‖ = 1 →
      C p p = ((E₀ - E : ℝ) : ℂ) + low p - correction p)
    (hLow : ∀ p : P, ‖p‖ = 1 → ‖low p - lowModel p‖ ≤ A * r⁻¹ ^ 7)
    (hCorr : ∀ p : P, ‖p‖ = 1 →
      ‖correction p - correctionModel p‖ ≤ B * r⁻¹ ^ 7) :
    |E - E₀ - sInf {a : ℝ | ∃ p : P, ‖p‖ = 1 ∧ a = (lowModel p - correctionModel p).re}| ≤
      (A + B) * r⁻¹ ^ 7 := by
  let model (p : P) : ℝ := (lowModel p - correctionModel p).re
  have hErr (p : P) (hp : ‖p‖ = 1) :
      |(C p p).re - (E₀ - E + model p)| ≤ (A + B) * r⁻¹ ^ 7 := by
    have heq : (C p p).re - (E₀ - E + model p) =
        ((low p - lowModel p) - (correction p - correctionModel p)).re := by
      rw [hSchur p hp]
      simp only [model, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
      ring
    rw [heq]
    calc
      _ ≤ ‖(low p - lowModel p) - (correction p - correctionModel p)‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖low p - lowModel p‖ + ‖correction p - correctionModel p‖ := norm_sub_le _ _
      _ ≤ (A + B) * r⁻¹ ^ 7 := by rw [add_mul]; exact add_le_add (hLow p hp) (hCorr p hp)
  obtain ⟨hUpper, p, hp, hLower⟩ := schurEnergyWitness_of_uniform_error C hPSD hKer model E₀ E _ hErr
  let values : Set ℝ := {a | ∃ q : P, ‖q‖ = 1 ∧ a = model q}
  have hpv : model p ∈ values := ⟨p, hp, rfl⟩
  have hbound : ∀ a ∈ values, E - E₀ - (A + B) * r⁻¹ ^ 7 ≤ a := by
    rintro a ⟨q, hq, rfl⟩
    linarith only [hUpper q hq]
  have hlo : E - E₀ - (A + B) * r⁻¹ ^ 7 ≤ sInf values :=
    le_csInf ⟨model p, hpv⟩ hbound
  have hhi : sInf values ≤ model p := csInf_le ⟨_, hbound⟩ hpv
  change |E - E₀ - sInf values| ≤ _
  exact abs_le.mpr ⟨by linarith only [hLower, hhi], by linarith only [hlo]⟩

/-- Assemble the sixth-order energy estimate from the physical source and
inverse bounds. All approximation hypotheses are needed only on unit low
vectors, including their superpositions. -/
theorem schur_threshold_abs_sub_dipole_effective_min_le
    {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : P →L⋆[ℂ] P →L[ℂ] ℂ)
    (hPSD : ∀ p, 0 ≤ (C p p).re)
    (hKer : ∃ p : P, p ≠ 0 ∧ ∀ q : P, C q p = 0)
    (low lowModel dipole : P → ℂ) (source dipoleSource : P → H)
    (G G₀ : H →L[ℂ] H) (E E₀ : ℝ)
    {r A I M X S B D : ℝ} (hr : 0 < r)
    (hSchur : ∀ p : P, ‖p‖ = 1 →
      C p p = ((E₀ - E : ℝ) : ℂ) + low p - inner ℂ (source p) (G (source p)))
    (hLow : ∀ p : P, ‖p‖ = 1 → ‖low p - lowModel p‖ ≤ A * r⁻¹ ^ 7)
    (hI : ‖G - G₀‖ ≤ I * r⁻¹) (hM : ‖G₀‖ ≤ M)
    (hX : ∀ p : P, ‖p‖ = 1 → ‖source p‖ ≤ X * r⁻¹ ^ 3)
    (hS : ∀ p : P, ‖p‖ = 1 → ‖dipoleSource p‖ ≤ S)
    (hB : ∀ p : P, ‖p‖ = 1 →
      ‖source p - ((r⁻¹ ^ 3 : ℝ) : ℂ) • dipoleSource p‖ ≤ B * r⁻¹ ^ 4)
    (hD : ∀ p : P, ‖p‖ = 1 →
      ‖inner ℂ (dipoleSource p) (G₀ (dipoleSource p)) - dipole p‖ ≤ D * r⁻¹) :
    |E - E₀ - sInf {a : ℝ | ∃ p : P, ‖p‖ = 1 ∧
        a = (lowModel p - (r⁻¹ ^ 6 : ℝ) • dipole p).re}| ≤
      (A + (X * I * X + B * M * X + S * M * B + D)) * r⁻¹ ^ 7 := by
  refine schur_threshold_abs_sub_effective_min_le C hPSD hKer low
    (fun p => inner ℂ (source p) (G (source p))) lowModel
    (fun p => (r⁻¹ ^ 6 : ℝ) • dipole p) E E₀ hSchur hLow ?_
  intro p hp
  exact norm_schurPairing_sub_dipole_le_inv_seventh G G₀
    (source p) (source p) (dipoleSource p) (dipoleSource p) (dipole p)
    hr hI hM (hX p hp) (hX p hp) (hS p hp) (hB p hp) (hB p hp) (hD p hp)


end Isomerization
