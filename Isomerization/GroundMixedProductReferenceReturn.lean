import Isomerization.GroundMixedProductReferenceGeometry
import Isomerization.AngularSublevelLift
import Isomerization.RigidTwoClusterLayout

open Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5500000 in
/-- A strict entrance arc meeting a negative physical product
reference gives an actual sublevel splice at the two specified
radii. The two trial bounds may use distinct leading inverse powers. -/
theorem joinedIn_groundMixedProductReference_at_fixed_axis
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
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hpq : p + q = k.val + 2)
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
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (H : Frames → ℝ) (hH : Continuous H)
    (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val) (U₀ U₁ : Frames) :
    let P := mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v z w α β k.succ.succ axis₀
    (∃ U, JoinedIn {W | H W < 0} U₀ U ∧ P U < 0) →
    P U₁ < 0 → H U₀ + C₁ / r₀.val < 0 → P U₁ + C₂ / r₁.val < 0 →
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
  intro P hArc hRef hEnd₀ hEnd₁ hBound₁ hBound₂
  obtain ⟨U, hLeft, hP⟩ := hArc
  obtain ⟨hPCont, hConnected⟩ := continuous_and_isPathConnected_mixedProductGroundCoefficient_of_axial
    m ν (Q false) (Q true) S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
    hp hq k hpq hLow₁ hLow₂ hLead₁ hLead₂
  have hRight := hConnected.joinedIn U hP U₁ hRef
  have hBound₂' (r : Ici L) (_ : 1 ≤ r.val) (U : Frames) :
      r.val ^ (k.val + 3) * (groundEnergy m (Y (r, U)) - D) ≤ P U + C₂ / r.val := by
    let c := twoClusterCentre axis₀ r.val
    have hSep : c true - c false = r.val • axis₀.val := by
      simp only [c, twoClusterCentre, if_true, Bool.false_eq_true, if_false, sub_zero]
    exact hBound₂ U.1 U.2 (Y (r, U)) c r.val r.property hSep (hLayout (r, U) false) (hLayout (r, U) true)
  have hRay₀ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₀)))
    D (H U₀) C₁ k₁ hLeft.source_mem hr₀ hEnd₀ (fun r hr => hBound₁ r hr U₀)
  have hRay₁ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₁)))
    D (P U₁) C₂ (k.val + 3) hRef hr₁ hEnd₁ (fun r hr => hBound₂' r hr U₁)
  exact joinedIn_lift_of_multipoleBounds_at_fixed_endpoints Y hY (groundEnergy m) D
    hH hPCont hLeft hRight C₁ C₂ k₁ (k.val + 3) hBound₁ hBound₂' r₀ r₁ hRay₀ hRay₁

end Isomerization
