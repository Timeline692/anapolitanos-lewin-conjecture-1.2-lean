import Isomerization.GroundMixedProductReferenceAngular
import Isomerization.GroundMixedProductReferenceReturn

open MeasureTheory Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5500000 in
/-- The strict eigenvalue comparison supplies the common negative point
in the labelled entrance arc. The physical Rayleigh estimates then
lift the splice to the actual molecular sublevel at prescribed radii. -/
theorem joinedIn_groundMixedProductReference_of_lt_angularEigenvalue
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v j))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hk : k.val < 3) (hpq : p + q = k.val + 2)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    {L : ℝ} (Y : Ici L × Frames → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre axis₀ p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2 a).toIsometry (Q a)))
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (H : Frames → ℝ) {eigenvalue : ℝ}
    (hH : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue H)
    (hOrder : eigenvalue < ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3)
    (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val) (U₀ U₁ : Frames) :
    let P := mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v z w α β k.succ.succ axis₀
    H U₀ < 0 → P U₁ < 0 → H U₀ + C₁ / r₀.val < 0 → P U₁ + C₂ / r₁.val < 0 →
    (∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ k₁ * (groundEnergy m (Y (r, U)) - D) ≤ H U + C₁ / r.val) →
    (∀ (A B : SpatialSO3) (W : Configuration m) (c : Bool → Spatial) (r : ℝ),
      L ≤ r → c true - c false = r • axis₀.val →
      nuclearFragmentConfiguration m W ν false = translate (nuclearFragment m ν false) (c false)
        (rotateConfiguration (nuclearFragment m ν false) A.toIsometry (Q false)) →
      nuclearFragmentConfiguration m W ν true = translate (nuclearFragment m ν true) (c true)
        (rotateConfiguration (nuclearFragment m ν true) B.toIsometry (Q true)) →
      r ^ (k.val + 3) * (groundEnergy m W - D) ≤ P (A, B) + C₂ / r) →
    JoinedIn {W | groundEnergy m W < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  intro P hStart hRef hEnd₀ hEnd₁ hBound₁ hBound₂
  have hArc := exists_joinedIn_negative_mixedProductReference_of_lt_angularEigenvalue
    m ν (Q false) (Q true) S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv μ hp hq k hk hpq
    hLow₁ hLow₂ hLead₁ hLead₂ H hH hOrder U₀ hStart
  exact joinedIn_groundMixedProductReference_at_fixed_axis m ν Q S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hp hq k hpq hLow₁ hLow₂ hLead₁ hLead₂ Y hY hLayout
    D C₁ C₂ k₁ H hH.continuous_f r₀ r₁ hr₀ hr₁ U₀ U₁ hArc hRef hEnd₀ hEnd₁ hBound₁ hBound₂

end Isomerization
