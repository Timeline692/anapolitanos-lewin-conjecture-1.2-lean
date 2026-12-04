import Isomerization.AngularStrictSupersolutionPicone
import Isomerization.AngularSO3ZeroMeasure
import Isomerization.AngularRotationFlow
import Isomerization.GroundQuinticEnergyReturn

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Axes" => (Fin 3 ⊕ Fin 4) × Bool
local notation "Frames" => SpatialSO3 × SpatialSO3

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inverse

/-- The strict supersolution comparison at the normalized fifth-degree
eigenvalue produces a common sign in the same direction component. -/
theorem exists_joinedIn_positiveDirections_and_quintic_reference_negative
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (e₀ : UnitSpatialSphere) (u p : UnitSpatialSphere → ℝ) (hu : Continuous u)
    (du Lu : Axes → SpatialSO3 → ℝ) (hdu : ∀ k, Continuous (du k)) (hLu : ∀ k, Continuous (Lu k))
    (hFirst : ∀ k U, HasDerivAt (fun t => u (axis e₀ (quadrupoleAverageRotation k t * U))) (du k U) 0)
    (hSecond : ∀ k U, HasDerivAt (fun t => du k (quadrupoleAverageRotation k t * U)) (Lu k U) 0)
    {η : ℝ} (hη : 0 < η)
    (hSuper : ∀ U, η ≤ (∑ k, quadrupoleAverageWeight k * Lu k U) + 10 * u (axis e₀ U))
    (hp : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun U => p (axis e₀ U)))
    (hNodal : ∀ᵐ U ∂μ, p (axis e₀ U) ≠ 0) (hStart : 0 < u e₀) :
    ∃ e : UnitSpatialSphere, JoinedIn {a | 0 < u a} e₀ e ∧ p e < 0 := by
  letI := secondCountableTopology_spatialSO3
  have h₀ : 0 < u (axis e₀ 1) := by simpa only [axis_one] using hStart
  obtain ⟨U, hU, hNeg⟩ := exists_negative_reference_in_positive_component_of_strict_angular_supersolution
    μ quadrupoleAverageRotation quadrupoleAverageWeight (fun k => (quadrupoleAverageWeight_pos k).le)
    continuous_quadrupoleAverageRotation quadrupoleAverageRotation_zero quadrupoleAverageRotation_add
    (by norm_num : (0 : ℝ) ≤ 10) hη (fun U => u (axis e₀ U)) du Lu
    (hu.comp (continuous_axis e₀)) hdu hLu hFirst hSecond hSuper hp hNodal 1 h₀
  have hJoin : JoinedIn {V : SpatialSO3 | 0 < u (axis e₀ V)} 1 U := hU
  have hArc : JoinedIn {a : UnitSpatialSphere | 0 < u a} (axis e₀ 1) (axis e₀ U) := by
    refine (hJoin.map (continuous_axis e₀)).mono ?_
    rintro a ⟨W, hW, he⟩
    change 0 < u (axis e₀ W) at hW
    change 0 < u a
    rwa [← he]
  exact ⟨axis e₀ U, by simpa only [axis_one] using hArc, hNeg⟩

set_option maxHeartbeats 1800000 in
/-- The angular comparison and a common spatial rotation connect the
original strict endpoint to the prescribed product-reference endpoint.
The reference is evaluated at the same molecule before and after the
alignment of the separation direction. -/
theorem joinedIn_groundQuinticReference_of_strict_angular_supersolution
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ : ℝ) (U₀ U₁ : Frames) (e₀ e₁ : UnitSpatialSphere)
    (u p : UnitSpatialSphere → ℝ) (hu : Continuous u) {P : Frames → ℝ}
    (hP : Continuous P) (hConnected : IsPathConnected {U | P U < 0})
    (hCov : ∀ a V, axis a V = e₁ → P (V * U₀.1, V * U₀.2) = p a)
    (du Lu : Axes → SpatialSO3 → ℝ) (hdu : ∀ k, Continuous (du k)) (hLu : ∀ k, Continuous (Lu k))
    (hFirst : ∀ k U, HasDerivAt (fun t => u (axis e₀ (quadrupoleAverageRotation k t * U))) (du k U) 0)
    (hSecond : ∀ k U, HasDerivAt (fun t => du k (quadrupoleAverageRotation k t * U)) (Lu k U) 0)
    {η : ℝ} (hη : 0 < η)
    (hSuper : ∀ U, η ≤ (∑ k, quadrupoleAverageWeight k * Lu k U) + 10 * u (axis e₀ U))
    (hp : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun U => p (axis e₀ U)))
    (hNodal : ∀ᵐ U ∂μ, p (axis e₀ U) ≠ 0) (hStart : 0 < u e₀) (hRef : P U₁ < 0)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ a,
      r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, (a, U₀))) - D) ≤ -u a + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, (e₁, U))) - D) ≤ P U + C₂ / r.val)
    (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val)
    (hEndpoint₀ : -u e₀ + C₁ / r₀.val < 0) (hEndpoint₁ : P U₁ + C₂ / r₁.val < 0) :
    JoinedIn {Q : Configuration m | groundEnergy m Q < D}
      (Y (r₀, (e₀, U₀))) (Y (r₁, (e₁, U₁))) := by
  obtain ⟨e, hArc, hNeg⟩ := exists_joinedIn_positiveDirections_and_quintic_reference_negative
    μ e₀ u p hu du Lu hdu hLu hFirst hSecond hη hSuper hp hNodal hStart
  obtain ⟨V, hV⟩ := axis_surjective e e₁
  have hCross : P (V * U₀.1, V * U₀.2) < 0 := (hCov e V hV).trans_lt hNeg
  exact joinedIn_groundQuinticReference_at_fixed_endpoints m ν Z Y hY hLayout D C₁ C₂ 6 U₀ U₁ e₀ e₁
    hu.neg hP hConnected (hArc.mono fun a ha => (neg_lt_zero.mpr ha : -u a < 0)) V hV hCross hRef
    hBound₁ hBound₂ r₀ r₁ hr₀ hr₁ hEndpoint₀ hEndpoint₁

end Isomerization
