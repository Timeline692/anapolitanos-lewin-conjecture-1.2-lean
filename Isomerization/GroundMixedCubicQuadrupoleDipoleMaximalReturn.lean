import Isomerization.GroundMaximalMomentPositiveTests
import Isomerization.GroundMixedCubicEqualReferenceReturn
import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.GroundMixedProductReferenceSeparation

open MeasureTheory Metric Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 11000000 in
/-- For maximal moment orders two and one, a negative cubic entrance
in the left dipole kernel reaches the negative ambient product reference
and can continue to any prescribed negative orientation of that reference. -/
theorem exists_joinedIn_groundMixedCubicQuadrupoleDipoleReference_of_maximal_orders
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
    (hMax₂ : ∀ μ : GroundCoefficientMixture a',
      (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν false Z₁ u' e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u' e 2 ≠ 0)
    (hMax₁ : ∀ ω : GroundCoefficientMixture b,
      (∀ e ∈ complexNullCone, ∀ d < 1, ω.axialMoment m ν true Z₂ v e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν true Z₂ v e 1 ≠ 0)
    (hLowRef : ∀ e ∈ complexNullCone, ∀ d < 2, ρ.axialMoment m ν false Z₁ u' e d = 0)
    (U₀ U₁ : SpatialSO3 × SpatialSO3) :
    let H (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ axis₀.val 3).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v
      (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i) ρ.weight τ.weight 3 axis₀
    H U₀ < 0 → P U₁ < 0 → Continuous H ∧ Continuous P ∧
      ∃ U, JoinedIn {V | H V < 0} U₀ U ∧ JoinedIn {V | P V < 0} U U₁ := by
  intro H P hStart hEnd
  have hLowLeft (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :=
    hLowRef e he 1 (by decide : 1 < 2)
  have hLowRight (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (d : ℕ) (hd : d < 1) :
      τ.axialMoment m ν true Z₂ v e d = 0 := by
    obtain rfl : d = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v τ.weight (fun j i => τ.coefficient j i) e hN₂
  have hLeadLeft := hMax₂ ρ hLowRef
  have hLeadRight := hMax₁ τ hLowRight
  obtain ⟨L, hQuad, hQuadMean⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two
    m ν false Z₁ u' h₁ hN₁ hu' u W hW hFamily hDipole hMax₂ ρ hLowLeft
  obtain ⟨d, hD⟩ := exists_posDef_dipole_pencil_of_maximal_axial_order_one m ν true Z₂ v h₂ hN₂ hv hMax₁
  let d₀ : Spatial := WithLp.toLp 2 d
  have hNonzero (j : Fin τ.size) : (fun i => τ.coefficient j i) ≠ 0 := by
    intro h
    have hZero : τ.coefficient j = 0 := (WithLp.equiv 2 _).injective h
    exact zero_ne_one (by simpa only [hZero, norm_zero] using τ.norm_coefficient j)
  have hDMean := bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef m ν true Z₂ v h₂ hN₂.le hv
    (fun j i => τ.coefficient j i) hNonzero τ.weight τ.weight_nonneg τ.sum_weight d₀ hD
  let Q : ∀ side : Bool, Configuration (nuclearFragment m ν side) :=
    Bool.rec (motive := fun side => Configuration (nuclearFragment m ν side)) Z₁ Z₂
  obtain ⟨U, hLeft, hNeg⟩ := exists_joinedIn_groundMixedCubicQuadrupoleDipoleReference_of_tests
    m ν Q S u v u' v ψ hψ (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i)
    ρ.weight τ.weight axis₀ L d₀ h₁ h₂ hN₁ hN₂ hu hv hu' hv hQuad hD hQuadMean hDMean
    haar hLowRef hLowRight hLeadLeft hLeadRight U₀ hStart
  obtain ⟨hP, hConnected⟩ := mixedProductGroundCubic_quadrupoleDipole_of_axial
    m ν Z₁ Z₂ S u' v (fun j i => ρ.coefficient j i) (fun j i => τ.coefficient j i)
    ρ.weight τ.weight axis₀ h₁ h₂ hN₁ hN₂ hu' hv hLowLeft hLeadLeft hLeadRight
  have he : ‖axis₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp axis₀.property
  have hH := (bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
    m ν Z₁ Z₂ S (fun i : a × b => u i.1) (fun i : a × b => v i.2)
    ψ ψ axis₀.val he h₁ h₂ hN₁ hN₂ (fun i => hu i.1) (fun i => hv i.2)).continuous_f
  exact ⟨hH, hP, U, hLeft, hConnected.joinedIn U hNeg U₁ hEnd⟩

end Isomerization
