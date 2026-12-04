import Isomerization.GroundMixedCubicEqualReferenceAngular
import Isomerization.GroundMixedCubicCompressedSeparation
import Isomerization.GroundMixedProductReferenceReturn

open MeasureTheory Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

section

variable
    {n : ℕ} {i j i' j' a b : Type*}
    [Fintype i] [Fintype j] [Fintype i'] [Fintype j'] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (u' : i' → sobolevGraphClosure S.card) (v' : j' → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0)
    (z : a → i' → ℂ) (w : b → j' → ℂ) (α : a → ℝ) (β : b → ℝ)
    (axis₀ : UnitSpatialSphere) (L : M →ₗ[ℝ] ℝ) (d : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u' i))
    (hv' : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v' j))
    (hQ : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false (Q false)) L u).PosDef)
    (hD : (bodyFrameDipoleGroundPencil m ν true (Q true) (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (d i : ℂ))).PosDef)
    (hQref : 0 < L (∫ x, (∑ a, α a * fragmentCoefficientDensity u' (z a) x) •
      bodyFrameChargeQuadrupole m ν false (Q false) x))
    (hDref : 0 < ⟪d, ∫ x, (∑ b, β b * fragmentCoefficientDensity v' (w b) x) •
      bodyFrameChargeDipole m ν true (Q true) x⟫_ℝ)

local notation "Entrance" => fun W : Frames => Complex.re (bodyFrameMultipoleMatrixCoefficient m ν
  (rotateConfiguration (nuclearFragment m ν false) (toIsometry (Prod.fst W)) (Q false))
  (rotateConfiguration (nuclearFragment m ν true) (toIsometry (Prod.snd W)) (Q true)) S
  (fun ij : i × j => rotateClosedForm (Finset.card S) (toIsometry (Prod.fst W)) (u (Prod.fst ij)))
  (fun ij : i × j => rotateClosedForm (n - Finset.card S) (toIsometry (Prod.snd W)) (v (Prod.snd ij)))
  ψ ψ (Subtype.val axis₀) 3)

local notation "Reference" =>
  mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u' v' z w α β 3 axis₀

local notation "AxialLeft" => bodyFrameComplexAxialMixedMoment m ν false (Q false)
  (LinearIsometryEquiv.refl ℝ Spatial) u' α z

local notation "AxialRight" => bodyFrameComplexAxialMixedMoment m ν true (Q true)
  (LinearIsometryEquiv.refl ℝ Spatial) v' β w

include hψ h₁ h₂ hN₁ hN₂ hu hv hu' hv' hQ hD hQref hDref in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 9500000 in
/-- A physical cubic entrance with the common positive compressed moment
tests reaches negativity of the quadrupole–dipole product reference. -/
theorem exists_joinedIn_groundMixedCubicQuadrupoleDipoleReference_of_tests
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ k < 2, AxialLeft e k = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ k < 1, AxialRight e k = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, AxialLeft e 2 ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, AxialRight e 1 ≠ 0)
    (U₀ : Frames) (hStart : Entrance U₀ < 0) :
    ∃ U, JoinedIn {W | Entrance W < 0} U₀ U ∧ Reference U < 0 := by
  rcases exists_joinedIn_cubicEntrance_negative_mixedProductReference_or_negativeProportional μ
    m ν (Q false) (Q true) S u' v' z w α β axis₀ (fun ij : i × j => u ij.1)
    (fun ij : i × j => v ij.2) ψ ψ h₁ h₂ hN₁ hN₂ hu' hv' (fun ij => hu ij.1) (fun ij => hv ij.2)
    (p := 2) (q := 1) (by decide) (by decide) (by decide) hLow₁ hLow₂ hLead₁ hLead₂ U₀ hStart with
    hArc | ⟨c, hc, hMultiple⟩
  · exact hArc
  · exfalso
    apply mixedProductGroundCubic_not_negativeProportional_of_quadrupoleDipole_tests
      m ν (Q false) (Q true) S u v u' v' ψ hψ z w α β axis₀ L d
      h₁ h₂ hN₁ hN₂ hu hv hu' hv' hQ hD hQref hDref
    exact ⟨-c, neg_pos.mpr hc, fun W => by simpa only [neg_neg] using hMultiple W⟩

include hψ h₁ h₂ hN₁ hN₂ hu hv hu' hv' hQ hD hQref hDref in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 9500000 in
/-- The angular splice and the physical product-reference return yield a
strict molecular sublevel path at the prescribed endpoints. -/
theorem joinedIn_groundMixedCubicQuadrupoleDipoleReference_of_tests
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ k < 2, AxialLeft e k = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ k < 1, AxialRight e k = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, AxialLeft e 2 ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, AxialRight e 1 ≠ 0)
    {R : ℝ} (Y : Ici R × Frames → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre axis₀ p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2 a).toIsometry (Q a)))
    (D C₁ C₂ : ℝ) (r₀ r₁ : Ici R) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val) (U₀ U₁ : Frames)
    (hStart : Entrance U₀ < 0) (hRef : Reference U₁ < 0)
    (hEnd₀ : Entrance U₀ + C₁ / r₀.val < 0) (hEnd₁ : Reference U₁ + C₂ / r₁.val < 0)
    (hBound₁ : ∀ r : Ici R, 1 ≤ r.val → ∀ U,
      r.val ^ 4 * (groundEnergy m (Y (r, U)) - D) ≤ Entrance U + C₁ / r.val)
    (hBound₂ : ∀ (A B : SpatialSO3) (W : Configuration m) (c : Bool → Spatial) (r : ℝ),
      R ≤ r → c true - c false = r • axis₀.val →
      nuclearFragmentConfiguration m W ν false = translate (nuclearFragment m ν false) (c false)
        (rotateConfiguration (nuclearFragment m ν false) A.toIsometry (Q false)) →
      nuclearFragmentConfiguration m W ν true = translate (nuclearFragment m ν true) (c true)
        (rotateConfiguration (nuclearFragment m ν true) B.toIsometry (Q true)) →
      r ^ 4 * (groundEnergy m W - D) ≤ Reference (A, B) + C₂ / r) :
    JoinedIn {W | groundEnergy m W < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  have hArc := exists_joinedIn_groundMixedCubicQuadrupoleDipoleReference_of_tests
    m ν Q S u v u' v' ψ hψ z w α β axis₀ L d h₁ h₂ hN₁ hN₂ hu hv hu' hv' hQ hD hQref hDref
    μ hLow₁ hLow₂ hLead₁ hLead₂ U₀ hStart
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have hEigen := bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
    m ν (Q false) (Q true) S (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) ψ ψ axis₀.val he
    h₁ h₂ hN₁ hN₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  exact joinedIn_groundMixedProductReference_at_fixed_axis
    m ν Q S u' v' z w α β axis₀ h₁ h₂ hN₁ hN₂ hu' hv'
    (p := 2) (q := 1) (by decide) (by decide) 1 (by decide)
    hLow₁ hLow₂ hLead₁ hLead₂ Y hY hLayout D C₁ C₂ 4 Entrance hEigen.continuous_f
    r₀ r₁ hr₀ hr₁ U₀ U₁ hArc hRef hEnd₀ hEnd₁ hBound₁ hBound₂

end
end Isomerization
