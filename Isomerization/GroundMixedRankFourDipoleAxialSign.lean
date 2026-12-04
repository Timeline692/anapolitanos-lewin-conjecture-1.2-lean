import Isomerization.GroundMixedRankFourDipoleConnectivity
import Isomerization.GroundMixedAxialMeanMoments

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
/-- The body's axial cancellation and leading witnesses for ranks four
and one directly certify continuity and strict-negative path connectivity
of the physical product reference on the whole labelled frame space. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuintic_rankFourDipole_of_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hLower : ∀ e ∈ complexNullCone, ∀ d < 4, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hRankFour : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 4 ≠ 0)
    (hDipole : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 ≠ 0) :
    let P := mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β e₀
    Continuous P ∧ IsPathConnected {U | P U < 0} := by
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).2
    (fun e he => hLower e he 1 (by decide))
  have hQ₁ := bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu
    (fun e he => hLower e he 2 (by decide))
  have hC₁ := bodyFrameMixedMeanOctupole_eq_zero_of_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu
    (fun e he => hLower e he 3 (by decide))
  have hP₁ := bodyFrameMixedChargeHexadecapolarPolynomial_ne_zero_of_axial m ν false Z₁ u α z h₁ hN₁.le hu hRankFour
  have hD₂ := bodyFrameMixedMeanDipole_ne_zero_of_axial m ν true Z₂ v β w h₂ hN₂.le hv hDipole
  exact ⟨continuous_mixedProductGroundQuintic_rankFourDipole m ν Z₁ Z₂ S u v z w α β e₀
      h₁ h₂ hN₁ hN₂ hu hv hC₁ hD₁ hQ₁,
    isPathConnected_mixedProductGroundQuintic_rankFourDipole m ν Z₁ Z₂ S u v z w α β e₀
      h₁ h₂ hN₁ hN₂ hu hv hC₁ hD₁ hQ₁ hP₁ hD₂⟩

end Isomerization
