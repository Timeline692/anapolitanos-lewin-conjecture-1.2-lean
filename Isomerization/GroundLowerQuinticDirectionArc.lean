import Isomerization.AngularEigenvalueStrictComparison
import Isomerization.AngularSO3ZeroMeasure
import Isomerization.AngularRotationFlow

open MeasureTheory Set

noncomputable section
namespace Isomerization

open SpatialSO3

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inverse

/-- A positive lobe of a harmonic of degree below five contains a
strictly negative reference direction of degree five. The orbit arc
projects to a path inside the original positive lobe of the sphere. -/
theorem exists_joinedIn_lowerPositiveDirections_and_quintic_reference_negative
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (e₀ : UnitSpatialSphere) (j : Fin 5) (u p : UnitSpatialSphere → ℝ)
    (hu : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight
      ((j.val : ℝ) * ((j.val : ℝ) + 1) / 3) (fun U => u (axis e₀ U)))
    (hp : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun U => p (axis e₀ U)))
    (hNodal : ∀ᵐ U ∂μ, p (axis e₀ U) ≠ 0) (hStart : 0 < u e₀) :
    ∃ e : UnitSpatialSphere, JoinedIn {a | 0 < u a} e₀ e ∧ p e < 0 := by
  letI := secondCountableTopology_spatialSO3
  have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
  have hProduct : (j.val : ℝ) * ((j.val : ℝ) + 1) ≤ 4 * 5 :=
    mul_le_mul hj (by linarith only [hj]) (by positivity) (by norm_num)
  have hEigenvalue : (j.val : ℝ) * ((j.val : ℝ) + 1) / 3 < 10 := by linarith only [hProduct]
  have h₀ : 0 < u (axis e₀ 1) := by simpa only [axis_one] using hStart
  obtain ⟨U, hU, hNeg⟩ := exists_negative_reference_in_positive_component_of_angular_eigenvalue_lt
    μ quadrupoleAverageRotation quadrupoleAverageWeight (fun k => (quadrupoleAverageWeight_pos k).le)
    continuous_quadrupoleAverageRotation quadrupoleAverageRotation_zero quadrupoleAverageRotation_add
    hEigenvalue hu hp hNodal 1 h₀
  have hJoin : JoinedIn {V : SpatialSO3 | 0 < u (axis e₀ V)} 1 U := hU
  have hArc : JoinedIn {a : UnitSpatialSphere | 0 < u a} (axis e₀ 1) (axis e₀ U) := by
    refine (hJoin.map (continuous_axis e₀)).mono ?_
    rintro a ⟨W, hW, he⟩
    change 0 < u (axis e₀ W) at hW
    change 0 < u a
    rwa [← he]
  exact ⟨axis e₀ U, by simpa only [axis_one] using hArc, hNeg⟩

end Isomerization
