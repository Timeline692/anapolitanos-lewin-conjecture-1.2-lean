import Isomerization.GroundQuarticOctupoleDipoleEntranceFlow
import Isomerization.GroundMixedQuarticOctupoleDipoleSeparation
import Isomerization.GroundMixedProductReferenceEqualAngular
import Isomerization.GroundMixedOctupoleDipoleConnectivity

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 12500 in
set_option maxHeartbeats 14000000 in
/-- A negative physical octupole–dipole coefficient in the compressed
entrance basis reaches the strict negative region of the ambient product
reference, and that region reaches every specified negative reference angle. -/
theorem exists_joinedIn_groundMixedOctupoleDipoleReference_of_maximal_orders
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (haar : Measure SpatialSO3) [IsFiniteMeasure haar] [haar.IsMulLeftInvariant] [haar.IsOpenPosMeasure]
    {n : ℕ} {a b a' : Type*} [Fintype a] [Fintype b] [Fintype a'] [DecidableEq a]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (u' : a' → sobolevGraphClosure S.card) (W : Matrix a' a ℂ)
    (ψ : a × b → ℂ) (hψ : ψ ≠ 0) (ρ : GroundCoefficientMixture a') (τ : GroundCoefficientMixture b)
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hW : Wᴴ * W = 1) (hFamily : ∀ i, u i = ∑ j, W j i • u' j)
    (hDipole : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u' i * W = 0)
    (hQuadrupole : ∀ l, Wᴴ * compressedFragmentQuadrupoleCoordinates
      (bodyFrameChargeQuadrupole m ν false Z₁) u' l * W = 0)
    (hMax₃ : ∀ μ : GroundCoefficientMixture a',
      (∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false Z₁ u' e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u' e 3 ≠ 0)
    (hMax₁ : ∀ ω : GroundCoefficientMixture b,
      (∀ e ∈ complexNullCone, ∀ d < 1, ω.axialMoment m ν true Z₂ v e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν true Z₂ v e 1 ≠ 0)
    (hLowRef : ∀ e ∈ complexNullCone, ∀ d < 3, ρ.axialMoment m ν false Z₁ u' e d = 0)
    (U₀ U₁ : SpatialSO3 × SpatialSO3) :
    let H (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ axis₀.val 4).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v
      (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i) ρ.weight τ.weight 4 axis₀
    H U₀ < 0 → P U₁ < 0 → Continuous H ∧ Continuous P ∧
      ∃ U, JoinedIn {V | H V < 0} U₀ U ∧ JoinedIn {V | P V < 0} U U₁ := by
  intro H P hStart hEnd
  have hLower (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (d : ℕ) (hd : d < 3) :=
    bodyFrameComplexAxialGroundMatrix_below_three_eq_zero_of_lower_compressions m ν false Z₁ u' u W
      h₁ hN₁ hu' hu hFamily hDipole hQuadrupole (LinearIsometryEquiv.refl ℝ Spatial) e he d hd
  obtain ⟨⟨hFlow⟩, Hₘ, hAnalytic, hExtend⟩ :=
    bodyFrameMultipoleMatrixCoefficient_quartic_octupoleDipole_flow_and_analytic m ν Z₁ Z₂ S u v ψ axis₀
      h₁ h₂ hN₁ hN₂ hu hv hLower
  have hLowRight (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (d : ℕ) (hd : d < 1) :
      τ.axialMoment m ν true Z₂ v e d = 0 := by
    obtain rfl : d = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v τ.weight (fun j i => τ.coefficient j i) e hN₂
  have hLeadLeft := hMax₃ ρ hLowRef
  have hLeadRight := hMax₁ τ hLowRight
  obtain ⟨hP, hConnected⟩ := continuous_and_isPathConnected_mixedProductGroundQuartic_octupoleDipole_of_axial
    m ν Z₁ Z₂ S u' v (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i) ρ.weight τ.weight
    axis₀ h₁ h₂ hN₁ hN₂ hu' hv hLowRef hLeadLeft hLeadRight
  have hCross := exists_joinedIn_negative_mixedProductReference_or_negativeProportional haar m ν Z₁ Z₂ S u' v
    (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i) ρ.weight τ.weight axis₀
    h₁ h₂ hN₁ hN₂ hu' hv (p := 3) (q := 1) (by decide) (by decide) 2 (by decide) (by decide)
    hLowRef hLowRight hLeadLeft hLeadRight H hFlow Hₘ hAnalytic hExtend (by norm_num) U₀ hStart
  rcases hCross with ⟨U, hLeft, hNegative⟩ | ⟨_, c, hc, hMultiple⟩
  · exact ⟨hFlow.continuous_f, hP, U, hLeft, hConnected.joinedIn U hNegative U₁ hEnd⟩
  · exact False.elim ((mixedProductGroundQuartic_not_negativeProportional_of_maximal_octupoleDipole
      m ν Z₁ Z₂ S u v u' W ψ hψ ρ τ axis₀ h₁ h₂ hN₁ hN₂ hu hv hu' hW hFamily hDipole hQuadrupole
      hMax₃ hMax₁ hLowRef) ⟨-c, neg_pos.mpr hc, fun U => by simpa only [neg_neg] using hMultiple U⟩)

end Isomerization
