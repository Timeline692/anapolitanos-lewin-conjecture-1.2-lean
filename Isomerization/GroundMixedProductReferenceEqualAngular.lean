import Isomerization.GroundMixedProductReferenceAngular
import Isomerization.GroundMixedProductReferenceAnalytic
import Isomerization.AngularFrameEigenvalueComparison

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3
local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5500000 in
/-- Up to total degree four, an analytic entrance coefficient of no greater
angular eigenvalue has a common negative point with the physical product
reference in its own negative component, or is a global negative multiple
of that reference at equal eigenvalue. -/
theorem exists_joinedIn_negative_mixedProductReference_or_negativeProportional
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hk : k.val < 3) (hpq : p + q = k.val + 2)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    (H : Frames → ℝ) {eigenvalue : ℝ}
    (hH : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue H)
    (Hₘ : M × M → ℝ) (hAnalytic : AnalyticOnNhd ℝ Hₘ univ)
    (hExtend : ∀ W : Frames, H W = Hₘ (W.1.val, W.2.val))
    (hOrder : eigenvalue ≤ ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3)
    (U₀ : Frames) (h₀ : H U₀ < 0) :
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k.succ.succ axis₀
    (∃ U, JoinedIn {V | H V < 0} U₀ U ∧ P U < 0) ∨
      (eigenvalue = ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3 ∧
        ∃ c : ℝ, c < 0 ∧ ∀ U : Frames, H U = c * P U) := by
  intro P
  letI : IsTopologicalGroup SpatialSO3 :=
    { continuous_mul := continuous_multiplication, continuous_inv := continuous_inverse }
  letI : SecondCountableTopology SpatialSO3 := secondCountableTopology_spatialSO3
  have hP := mixedProductGroundCoefficient_flowEigenfunction_of_axial m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hp hq k hk hpq hLow₁ hLow₂
  have hNodal := ae_mixedProductBodyFrameCoefficient_ne_zero_prod m ν Z₁ Z₂ S u v z w α β k.succ.succ
    h₁ h₂ hN₁.le hN₂.le hu hv μ axis₀ hpq hLow₁ hLow₂ hLead₁ hLead₂ hP.continuous_f
  obtain ⟨Pₘ, hPₘ, hPext⟩ := mixedProductBodyFrameCoefficient_has_analytic_extension
    m ν Z₁ Z₂ S u v z w α β k.succ.succ axis₀ h₁ h₂ hN₁.le hN₂.le hu hv
  simpa only [Pi.neg_apply, neg_pos, neg_neg] using
    exists_joinedIn_commonNegative_or_negativeProportional (μ.prod μ)
      hOrder hH.neg hP hNodal (fun Q => -Hₘ Q) Pₘ hAnalytic.neg hPₘ
      (fun W => congrArg Neg.neg (hExtend W)) hPext U₀ (neg_pos.mpr h₀)

end Isomerization
