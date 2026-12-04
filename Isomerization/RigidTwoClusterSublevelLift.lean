import Isomerization.AngularSublevelLift
import Isomerization.Translation

open Set

noncomputable section
namespace Isomerization

/-- The compact angular bridge applied in the actual anchored Coulomb
sublevel. Anchoring preserves the energy and both prescribed endpoints. -/
theorem joinedIn_anchoredCoulomb_of_multipoleBounds_at_fixed_endpoints
    {A : Type*} [TopologicalSpace A] {m : Molecule} (i : Fin m.nuclei) {L : ℝ}
    (Y : Ici L × A → Configuration m) (hY : Continuous Y) (D : ℝ)
    {a b w : A} {H P : A → ℝ} (hH : Continuous H) (hP : Continuous P)
    (left : JoinedIn {q | H q < 0} a w) (right : JoinedIn {q | P q < 0} w b)
    (C₁ C₂ : ℝ) (k₁ k₂ : ℕ)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ q,
      r.val ^ k₁ * (groundEnergy m (Y (r, q)) - D) ≤ H q + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ q,
      r.val ^ k₂ * (groundEnergy m (Y (r, q)) - D) ≤ P q + C₂ / r.val)
    (r₀ r₁ : Ici L)
    (hRay₀ : ∀ r : Ici L, r₀.val ≤ r.val → groundEnergy m (Y (r, a)) < D)
    (hRay₁ : ∀ r : Ici L, r₁.val ≤ r.val → groundEnergy m (Y (r, b)) < D) :
    JoinedIn {x : AnchoredConfiguration m i | groundEnergy m x.val < D}
      (anchorConfiguration i (Y (r₀, a))) (anchorConfiguration i (Y (r₁, b))) := by
  have hJoin := joinedIn_lift_of_multipoleBounds_at_fixed_endpoints Y hY (groundEnergy m) D hH hP
    left right C₁ C₂ k₁ k₂ hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁
  refine (hJoin.map (continuous_anchorConfiguration i)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  change groundEnergy m (anchorConfiguration i x).val < D
  rwa [groundEnergy_anchorConfiguration]

end Isomerization
