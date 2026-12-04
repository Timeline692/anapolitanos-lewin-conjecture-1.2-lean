import Isomerization.GroundMixedQuinticNonvanishing
import Isomerization.GroundMixedAxialPolynomial
import Isomerization.HarmonicNullConeNonvanishing

open Filter MeasureTheory Set

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The left and right leading moments need only be nonzero at possibly
different null directions. Their polynomial dependence gives a common
direction, and consequently nonvanishing on each fixed-axis Haar orbit. -/
theorem ae_bodyFrameMixedGroundCoulombFifth_ne_zero_of_separate_axial_witnesses
    {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
    (α : a → ℝ) (β : b → ℝ) (z : a → ι → ℂ) (w : b → κ → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (axisStart : UnitSpatialSphere)
    {p q : ℕ} (hpq : p + q = 5)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ U₁ u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ U₂ v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁ U₁ u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂ U₂ v β w e q ≠ 0) :
    ∀ᵐ U ∂μ, bodyFrameMixedGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v α β z w (axis axisStart U).val ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν false Z₁ U₁ h₁ hNe₁ u hu α z p
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν true Z₂ U₂ h₂ hNe₂ v hv β w q
  have hPN : ∃ e ∈ complexNullCone, P.eval e ≠ 0 := by simpa only [hP] using hL
  have hQN : ∃ e ∈ complexNullCone, Q.eval e ≠ 0 := by simpa only [hQ] using hR
  obtain ⟨e, he, hBoth⟩ := exists_complexNullCone_eval_mul_ne_zero hPN hQN
  rw [map_mul, hP, hQ, mul_ne_zero_iff] at hBoth
  exact ae_bodyFrameMixedGroundCoulombFifth_ne_zero_of_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv μ axisStart e he hpq (hLeft e he) (hRight e he) hBoth.1 hBoth.2

end Isomerization
