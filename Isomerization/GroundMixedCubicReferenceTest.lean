import Isomerization.GroundMixedCubicReferenceSeparation
import Isomerization.CoulombQuadrupoleInjectivity

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

open private quadraticValue quadraticValue_sum_smul eq_zero_of_unit_quadraticValue_zero
  from Isomerization.CoulombQuadrupoleInjectivity in
private theorem separated_quadrupoleDipole_test_eq_of_axial_eq
    {a b : Type*} [Fintype a] [Fintype b]
    (Q : a → M) (D : a → Spatial) (Q' : b → M) (D' : b → Spatial)
    (hQ : ∀ i, (Q i)ᵀ = Q i) (hQ' : ∀ i, (Q' i)ᵀ = Q' i) (c : ℝ)
    (hAxes : ∀ d e : UnitSpatialSphere,
      (∑ i, ⟪d.val, (Q i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D i⟫_ℝ) =
        c * ∑ i, ⟪d.val, (Q' i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D' i⟫_ℝ)
    (L : M →ₗ[ℝ] ℝ) (R : Spatial →ₗ[ℝ] ℝ) :
    (∑ i, L (Q i) * R (D i)) = c * ∑ i, L (Q' i) * R (D' i) := by
  have hVal (A : M) (x : Spatial) : quadraticValue A x = ⟪x, A.toEuclideanLin x⟫_ℝ := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [quadraticValue, star_trivial, Matrix.ofLp_toEuclideanLin_apply]
  have hSub (A B : M) (x : Spatial) :
      quadraticValue (A - c • B) x = quadraticValue A x - c * quadraticValue B x := by
    simp only [quadraticValue, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hMatrices (e : UnitSpatialSphere) :
      (∑ i, ⟪e.val, D i⟫_ℝ • Q i) = c • ∑ i, ⟪e.val, D' i⟫_ℝ • Q' i := by
    apply sub_eq_zero.mp
    apply eq_zero_of_unit_quadraticValue_zero
    · simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_sum, hQ, hQ']
    · intro d
      rw [hSub, quadraticValue_sum_smul, quadraticValue_sum_smul]
      simp only [hVal, mul_comm ⟪e.val, D _⟫_ℝ, mul_comm ⟪e.val, D' _⟫_ℝ]
      exact sub_eq_zero.mpr (hAxes d e)
  have hScalars (e : UnitSpatialSphere) : (∑ i, L (Q i) * ⟪e.val, D i⟫_ℝ) =
      c * ∑ i, L (Q' i) * ⟪e.val, D' i⟫_ℝ := by
    have h := congrArg L (hMatrices e)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simpa only [mul_comm ⟪e.val, D _⟫_ℝ, mul_comm ⟪e.val, D' _⟫_ℝ] using h
  have hVectors : (∑ i, L (Q i) • D i) = c • ∑ i, L (Q' i) • D' i := by
    apply sub_eq_zero.mp
    let x := (∑ i, L (Q i) • D i) - c • ∑ i, L (Q' i) • D' i
    change x = 0
    by_contra hx
    have hxNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let e : UnitSpatialSphere := ⟨‖x‖⁻¹ • x, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxNorm.le),
        inv_mul_cancel₀ hxNorm.ne']⟩
    have h0 : ⟪e.val, x⟫_ℝ = 0 := by
      simp only [x, inner_sub_right, inner_sum, real_inner_smul_right]
      exact sub_eq_zero.mpr (hScalars e)
    change ⟪‖x‖⁻¹ • x, x⟫_ℝ = 0 at h0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    exact (mul_ne_zero (inv_ne_zero hxNorm.ne') (pow_ne_zero _ hxNorm.ne')) h0
  have h := congrArg R hVectors
  simpa only [map_sum, map_smul, smul_eq_mul] using h

set_option maxHeartbeats 5500000 in
/-- Equality of the full cubic angular functions forces equality of
every separated quadrupole-left, dipole-right moment test. The opposite
bidegree may be present in either function. -/
theorem cubicDipoleQuadrupoleAngularKernel_ordered_test_eq_of_proportional
    {a b : Type*} [Fintype a] [Fintype b]
    (axis₀ : UnitSpatialSphere)
    (D₁ D₂ : a → Spatial) (Q₁ Q₂ : a → M)
    (D₁' D₂' : b → Spatial) (Q₁' Q₂' : b → M)
    (hQ₁ : ∀ i, (Q₁ i)ᵀ = Q₁ i) (hQ₁' : ∀ i, (Q₁' i)ᵀ = Q₁' i)
    (c : ℝ) (L : M →ₗ[ℝ] ℝ) (R : Spatial →ₗ[ℝ] ℝ)
    (hProp : ∀ p,
      (∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p) =
        c * ∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p) :
    (∑ i, L (Q₁ i) * R (D₂ i)) = c * ∑ i, L (Q₁' i) * R (D₂' i) := by
  apply separated_quadrupoleDipole_test_eq_of_axial_eq _ _ _ _ hQ₁ hQ₁' c _ L R
  intro d e
  obtain ⟨U, V, V₁, V₂, V₃, hExtract⟩ := exists_cubicDipoleQuadrupoleAngularKernel_axial_test axis₀ d e
  let F (i : a) := cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i)
  let G (i : b) := cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i)
  have hF : (∑ i, F i (U, V)) + (∑ i, F i (U, V₁)) -
      (∑ i, F i (U, V₂)) - (∑ i, F i (U, V₃)) =
      -18 * ∑ i, ⟪d.val, (Q₁ i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D₂ i⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (hExtract (D₁ i) (D₂ i) (Q₁ i) (Q₂ i)).trans (mul_assoc _ _ _)
  have hG : (∑ i, G i (U, V)) + (∑ i, G i (U, V₁)) -
      (∑ i, G i (U, V₂)) - (∑ i, G i (U, V₃)) =
      -18 * ∑ i, ⟪d.val, (Q₁' i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D₂' i⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (hExtract (D₁' i) (D₂' i) (Q₁' i) (Q₂' i)).trans (mul_assoc _ _ _)
  have h (p : SpatialSO3 × SpatialSO3) : (∑ i, F i p) = c * ∑ i, G i p := hProp p
  have hh := calc
    -18 * (∑ i, ⟪d.val, (Q₁ i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D₂ i⟫_ℝ) =
        (∑ i, F i (U, V)) + (∑ i, F i (U, V₁)) - (∑ i, F i (U, V₂)) - (∑ i, F i (U, V₃)) := hF.symm
    _ = c * ((∑ i, G i (U, V)) + (∑ i, G i (U, V₁)) -
        (∑ i, G i (U, V₂)) - (∑ i, G i (U, V₃))) := by simp only [h]; ring
    _ = -18 * (c * ∑ i, ⟪d.val, (Q₁' i).toEuclideanLin d.val⟫_ℝ * ⟪e.val, D₂' i⟫_ℝ) := by
      rw [hG]
      ring
  linarith only [hh]

end Isomerization
