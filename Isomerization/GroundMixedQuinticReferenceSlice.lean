import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundMixedQuinticAllFrames

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β

/-- Alignment by a common proper rotation preserves the literal
ensemble coefficient used on the product reference ray. -/
theorem mixedProductBodyFrameQuintic_commonRotation
    (e f : UnitSpatialSphere) (V : SpatialSO3) (U : SpatialSO3 × SpatialSO3)
    (hAxis : axis e V = f) :
    Quintic f (V * U.1, V * U.2) = Quintic e U := by
  have hDirection : V.toIsometry e.val = f.val := congrArg Subtype.val hAxis
  unfold mixedProductBodyFrameQuintic
  refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
  simpa only [toIsometry_mul, hDirection] using congrArg Complex.re
    (bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S U.1.toIsometry
      U.2.toIsometry V.toIsometry (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) e.val 5)

variable (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u k))
  (hv : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v k))

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem mixedProductBodyFrameQuintic_eq_fifth (e : UnitSpatialSphere) (U : SpatialSO3 × SpatialSO3) :
    Quintic e U =
      bodyFrameMixedGroundCoulombFifth m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry u v α β z w e.val := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  exact (weightedBodyFrameGroundCoulombFifth_of_unit m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) (fun ab : a × b => α ab.1 * β ab.2)
    (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2)
    h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) he).symm

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- On each frozen fragment pair the actual coefficient is the
quintic eigenfunction required by the Haar sign comparison. -/
def mixedProductBodyFrameQuintic_axis_flowEigenfunction
    (e₀ : UnitSpatialSphere) (U : SpatialSO3 × SpatialSO3) :
    AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun V => Quintic (axis e₀ V) U) := by
  have hEq := funext fun V => mixedProductBodyFrameQuintic_eq_fifth m ν Z₁ Z₂ S u v z w α β
    h₁ h₂ hNe₁ hNe₂ hu hv (axis e₀ V) U
  rw [hEq]
  exact weightedBodyFrameGroundCoulombFifth_axis_flowEigenfunction m ν Z₁ Z₂ S
    U.1.toIsometry U.2.toIsometry (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
    (fun ab : a × b => α ab.1 * β ab.2)
    (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2)
    h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) e₀

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem ae_mixedProductBodyFrameQuintic_ne_zero_on_slice
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (e₀ : UnitSpatialSphere) (U : SpatialSO3 × SpatialSO3) {p q : ℕ} (hpq : p + q = 5)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0) :
    ∀ᵐ V ∂μ, Quintic (axis e₀ V) U ≠ 0 := by
  refine (ae_bodyFrameMixedGroundCoulombFifth_ne_zero_for_all_frames m ν Z₁ Z₂ S u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv hLeft hRight hpq hL hR U.1.toIsometry U.2.toIsometry μ e₀).mono ?_
  intro V hV
  rw [mixedProductBodyFrameQuintic_eq_fifth m ν Z₁ Z₂ S u v z w α β h₁ h₂ hNe₁ hNe₂ hu hv]
  exact hV

end Isomerization
