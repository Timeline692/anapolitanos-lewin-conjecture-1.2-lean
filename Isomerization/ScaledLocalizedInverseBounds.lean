import Isomerization.FullDecoupledGroundInverse
import Isomerization.DipoleSchurError

noncomputable section

namespace Isomerization

/-- When the ground cutoff error is at most one half, the sum of the two
weak residual coefficients has a uniform inverse-radius majorant. -/
theorem scaledLocalizedInverse_residualSum_le (m₁ m₂ : Molecule) (n : ℕ)
    {E g δ R D L : ℝ} (hg : 0 < g) (hδ : δ ≤ 1 / 2) (hR : 0 < R) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    let c := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
    let cR := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * (D / R) + L / R))
    let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    let κ := fullDecoupledComplementCoercivity m₁ m₂ n E g
    0 ≤ cR * κ⁻¹ + cR * b / (1 - δ) * g⁻¹ ∧
      cR * κ⁻¹ + cR * b / (1 - δ) * g⁻¹ ≤ c * (κ⁻¹ + 2 * b * g⁻¹) / R := by
  intro c cR b κ
  have hκ : 0 < κ := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hg
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hcR : 0 ≤ cR := by dsimp only [cR]; positivity
  have hden : 0 < 1 - δ := by linarith only [hδ]
  have hinv : (1 - δ)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hden).mpr
    linarith only [hδ]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ cR * κ⁻¹ + 2 * (cR * b) * g⁻¹ := by
      rw [div_eq_mul_inv, mul_comm 2 (cR * b)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (mul_nonneg hcR hb))
        (inv_nonneg.mpr hg.le)) _
    _ = _ := by dsimp only [cR, c]; simp only [div_eq_mul_inv]; ring

theorem scaledLocalizedInverse_gap_lower {g η : ℝ} (hg : 0 ≤ g) (hη : 0 ≤ η) (hη₁ : η ≤ 1 / 2) :
    g / 2 ≤ g * (1 - η ^ 2) := by
  have hs := (sq_le_sq₀ hη (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr hη₁
  calc
    g / 2 = g * (1 / 2) := by ring
    _ ≤ g * (1 - η ^ 2) := mul_le_mul_of_nonneg_left (by linarith only [hs]) hg

end Isomerization
