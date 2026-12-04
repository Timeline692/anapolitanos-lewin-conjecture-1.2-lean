import Isomerization.GroundMixedAxialRotation
import Isomerization.GroundMixedCoulombMomentCancellation
import Isomerization.GroundMixedQuinticMomentCriterion

open Filter MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
  (α : a → ℝ) (β : b → ℝ) (z : a → ι → ℂ) (w : b → κ → ℂ)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

local notation "IdentityFrame" => LinearIsometryEquiv.refl ℝ Spatial

variable {p q : ℕ}
  (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
    bodyFrameComplexAxialMixedMoment m ν false Z₁ IdentityFrame u α z e d = 0)
  (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
    bodyFrameComplexAxialMixedMoment m ν true Z₂ IdentityFrame v β w e d = 0)

include hLeft in
private theorem bodyFrame_lower_left (A : Spatial ≃ₗᵢ[ℝ] Spatial) :
    ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁ A u α z e d = 0 := by
  intro e he d hd
  exact (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff
    m ν false Z₁ A u α z d).2 (fun y hy => hLeft y hy d hd) e he

include hRight in
private theorem bodyFrame_lower_right (B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂ B v β w e d = 0 := by
  intro e he d hd
  exact (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff
    m ν true Z₂ B v β w d).2 (fun y hy => hRight y hy d hd) e he

include h₁ h₂ hNe₁ hNe₂ hu hv hLeft hRight in
/-- Cancellation established once in each body frame applies at every
independent orientation, including the lower Rayleigh conditions. -/
theorem mixedProduct_neutralRayleighCoefficient_eq_zero_for_all_frames
    (hpq : p + q = 5) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Spatial) (hx : ‖x‖ = 1)
    (k : Fin 4) (hk : k < 3) :
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      neutralRayleighCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) A Z₁)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
        (fun ij : ι × κ => rotateClosedForm S.card A (u ij.1))
        (fun ij : ι × κ => rotateClosedForm (n - S.card) B (v ij.2))
        x (WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)) 0 k) = 0 := by
  exact mixedProduct_neutralRayleighCoefficient_eq_zero_of_lower_axial m ν Z₁ Z₂ S A B u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv hpq
    (bodyFrame_lower_left m ν Z₁ S u α z hLeft A)
    (bodyFrame_lower_right m ν Z₂ S v β w hRight B)
    x hx k hk

include h₁ h₂ hNe₁ hNe₂ hu hv hLeft hRight in
/-- The same two body-frame witnesses certify the nonzero quintic on
every independently rotated pair of fragments and every fixed-axis slice. -/
theorem ae_bodyFrameMixedGroundCoulombFifth_ne_zero_for_all_frames
    (hpq : p + q = 5)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁ IdentityFrame u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂ IdentityFrame v β w e q ≠ 0)
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3] (μ : Measure SpatialSO3)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (axisStart : UnitSpatialSphere) :
    ∀ᵐ U ∂μ, bodyFrameMixedGroundCoulombFifth m ν Z₁ Z₂ S A B u v α β z w (axis axisStart U).val ≠ 0 := by
  exact ae_bodyFrameMixedGroundCoulombFifth_ne_zero_of_separate_axial_witnesses m ν Z₁ Z₂ S A B u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv μ axisStart hpq
    (bodyFrame_lower_left m ν Z₁ S u α z hLeft A)
    (bodyFrame_lower_right m ν Z₂ S v β w hRight B)
    ((bodyFrameComplexAxialMixedMoment_exists_cone_ne_zero_rotation_iff m ν false Z₁ A u α z p).2 hL)
    ((bodyFrameComplexAxialMixedMoment_exists_cone_ne_zero_rotation_iff m ν true Z₂ B v β w q).2 hR)

end Isomerization
