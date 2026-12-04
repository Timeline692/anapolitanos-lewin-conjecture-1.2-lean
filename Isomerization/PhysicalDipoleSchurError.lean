import Isomerization.PhysicalPerturbedWeakInverse
import Isomerization.DipoleSchurError

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

/-- A mass-bounded perturbation of the cutoff complement gives an actual weak
inverse and an order-seven dipole approximation on the same physical space. -/
theorem exists_physicalPerturbedWeakInverse_dipole_error
    {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (B B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ) (U₀ : H →L[ℂ] D)
    {g κ δ r I M : ℝ} (hg : 0 < g) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδg : δ ≤ g / 2)
    (hr : 0 < r) (hRate : δ ≤ I * r⁻¹)
    (hAdj : ∀ x y, conj (B x y) = B y x)
    (hMass : ∀ v, g * ‖J v‖ ^ 2 ≤ (B₀ v v).re)
    (hGraph : ∀ v, κ * ‖v‖ ^ 2 ≤ (B₀ v v).re)
    (hSolve₀ : ∀ f v, B₀ v (U₀ f) = inner ℂ (J v) f)
    (hDiff : ∀ x y, ‖B x y - B₀ x y‖ ≤ δ * ‖J x‖ * ‖J y‖)
    (hM : ‖J.comp U₀‖ ≤ M) :
    ∃ U : H →L[ℂ] D, (∀ f v, B v (U f) = inner ℂ (J v) f) ∧
      ∀ (x y s t : H) (z : ℂ) {X Y S A F C : ℝ},
        ‖x‖ ≤ X * r⁻¹ ^ 3 → ‖y‖ ≤ Y * r⁻¹ ^ 3 → ‖s‖ ≤ S →
        ‖x - ((r⁻¹ ^ 3 : ℝ) : ℂ) • s‖ ≤ A * r⁻¹ ^ 4 →
        ‖y - ((r⁻¹ ^ 3 : ℝ) : ℂ) • t‖ ≤ F * r⁻¹ ^ 4 →
        ‖inner ℂ s ((J.comp U₀) t) - z‖ ≤ C * r⁻¹ →
        ‖inner ℂ x ((J.comp U) y) - (r⁻¹ ^ 6 : ℝ) • z‖ ≤
          (X * (I / ((g / 2) * g)) * Y + A * M * Y + S * M * F + C) * r⁻¹ ^ 7 := by
  obtain ⟨U, hU, _, hCompare⟩ :=
    exists_physicalPerturbedWeakInverse J B B₀ U₀ hg hκ hδ (by linarith) hAdj hMass hGraph hSolve₀ hDiff
  have hDen : (g / 2) * g ≤ (g - δ) * g :=
    mul_le_mul_of_nonneg_right (by linarith) hg.le
  have hDenPos : 0 < (g / 2) * g := mul_pos (half_pos hg) hg
  have hInv : ‖J.comp U - J.comp U₀‖ ≤ (I / ((g / 2) * g)) * r⁻¹ := calc
    _ ≤ δ / ((g - δ) * g) := hCompare
    _ ≤ δ / ((g / 2) * g) := div_le_div_of_nonneg_left hδ hDenPos hDen
    _ ≤ (I * r⁻¹) / ((g / 2) * g) := div_le_div_of_nonneg_right hRate hDenPos.le
    _ = _ := mul_div_right_comm _ _ _
  refine ⟨U, hU, ?_⟩
  intro x y s t z X Y S A F C hX hY hS hA hF hC
  exact norm_schurPairing_sub_dipole_le_inv_seventh (J.comp U) (J.comp U₀) x y s t z hr
    hInv hM hX hY hS hA hF hC

end Isomerization

