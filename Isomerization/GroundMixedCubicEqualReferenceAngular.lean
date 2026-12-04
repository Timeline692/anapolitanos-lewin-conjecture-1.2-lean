import Isomerization.GroundMixedProductReferenceEqualAngular
import Isomerization.GroundCubicEntranceAnalytic

open MeasureTheory

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- The actual cubic entrance either admits a strict common-negative arc
with the physical cubic product reference or is globally its negative
multiple. Both possible cubic reference bidegrees are covered. -/
theorem exists_joinedIn_cubicEntrance_negative_mixedProductReference_or_negativeProportional
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {ι i j a b : Type*} [Fintype ι] [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (u₀ : ι → sobolevGraphClosure S.card) (v₀ : ι → sobolevGraphClosure (n - S.card)) (ψ ψ' : ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu₀ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u₀ i))
    (hv₀ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v₀ i))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 3)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    (U₀ : Frames) :
    let H (U : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry Z₂) S
      (fun i => rotateClosedForm S.card U.1.toIsometry (u₀ i))
      (fun i => rotateClosedForm (n - S.card) U.2.toIsometry (v₀ i)) ψ ψ' axis₀.val 3).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 3 axis₀
    H U₀ < 0 → (∃ U, JoinedIn {V | H V < 0} U₀ U ∧ P U < 0) ∨
      ∃ c : ℝ, c < 0 ∧ ∀ U : Frames, H U = c * P U := by
  intro H P hStart
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have hFlow := bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
    m ν Z₁ Z₂ S u₀ v₀ ψ ψ' axis₀.val he h₁ h₂ hN₁ hN₂ hu₀ hv₀
  obtain ⟨Hₘ, hAnalytic, hExtend⟩ :=
    bodyFrameMultipoleMatrixCoefficient_third_re_has_analytic_extension_of_ground
      m ν Z₁ Z₂ S u₀ v₀ ψ ψ' axis₀.val he h₁ h₂ hN₁ hN₂ hu₀ hv₀
  have hOrder : (8 / 3 : ℝ) ≤ ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3 := by
    have hCases : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases exists_joinedIn_negative_mixedProductReference_or_negativeProportional μ
    m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hp hq 1 (by decide) hpq
    hLow₁ hLow₂ hLead₁ hLead₂ H hFlow Hₘ hAnalytic hExtend hOrder U₀ hStart with hArc | hMultiple
  · exact Or.inl hArc
  · exact Or.inr hMultiple.2

end Isomerization
