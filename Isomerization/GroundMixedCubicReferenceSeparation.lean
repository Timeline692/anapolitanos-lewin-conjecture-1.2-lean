import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.DipoleBodyTensor

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

open private matrix_toEuclideanLin_mul inverse_val_transpose from Isomerization.ProductDipoleReferenceConnectivity in
private theorem rotateQuadrupole_toEuclideanLin_apply (U : SpatialSO3) (Q : M) (x : Spatial) :
    (rotateQuadrupole U Q).toEuclideanLin (toIsometry U x) =
      toIsometry U (Q.toEuclideanLin x) := by
  have hInv : toIsometry U⁻¹ (toIsometry U x) = x := by
    change (toIsometry U⁻¹ * toIsometry U) x = x
    rw [← toIsometry_mul, inv_mul_cancel, toIsometry_one]
    rfl
  change (U.val * Q * U.valᵀ).toEuclideanLin (toIsometry U x) = _
  simp only [matrix_toEuclideanLin_mul, ← inverse_val_transpose, ← toIsometry_apply, hInv]

private theorem coulombDipoleQuadrupoleBilinear_common_rotation
    (U : SpatialSO3) (e d : Spatial) (Q : M) :
    coulombDipoleQuadrupoleBilinear (toIsometry U e) (toIsometry U d) (rotateQuadrupole U Q) =
      coulombDipoleQuadrupoleBilinear e d Q := by
  simp only [coulombDipoleQuadrupoleBilinear_apply, rotateQuadrupole_toEuclideanLin_apply,
    (toIsometry U).inner_map_map]

private theorem toEuclideanLin_firstAxis (Q : M) (i : Fin 3) :
    Q.toEuclideanLin (dipoleDirectionAxis 0) i = Q i 0 := by
  rw [dipoleDirectionAxis, EuclideanSpace.basisFun_apply]
  change WithLp.ofLp (Q.toEuclideanLin (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) i = _
  rw [Matrix.ofLp_toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single_one]
  rfl

private theorem coulombDipoleQuadrupoleBilinear_firstAxis (d : Spatial) (Q : M) :
    coulombDipoleQuadrupoleBilinear (dipoleDirectionAxis 0) d Q =
      (9 / 2 : ℝ) * d 0 * Q 0 0 - 3 * (d 1 * Q 1 0 + d 2 * Q 2 0) := by
  have hDot : ⟪d, Q.toEuclideanLin (dipoleDirectionAxis 0)⟫_ℝ = ∑ i, d i * Q i 0 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ => congrArg (d i * ·) (toEuclideanLin_firstAxis Q i)
  have hAxis (x : Spatial) : ⟪dipoleDirectionAxis 0, x⟫_ℝ = x 0 :=
    EuclideanSpace.basisFun_inner (Fin 3) ℝ x 0
  rw [coulombDipoleQuadrupoleBilinear_apply, hDot, hAxis, hAxis, toEuclideanLin_firstAxis, Fin.sum_univ_three]
  ring

private theorem toIsometry_apply_diagonal (U : SpatialSO3) (s : Fin 3 → ℝ)
    (hU : U.val = Matrix.diagonal s) (x : Spatial) (i : Fin 3) :
    toIsometry U x i = s i * x i := by
  rw [SpatialSO3.toIsometry_apply, hU]
  change WithLp.ofLp ((Matrix.diagonal s).toEuclideanLin x) i = _
  rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_diagonal]
  rfl

private theorem rotateQuadrupole_apply_diagonal (U : SpatialSO3) (s : Fin 3 → ℝ)
    (hU : U.val = Matrix.diagonal s) (Q : M) (i j : Fin 3) :
    rotateQuadrupole U Q i j = s i * Q i j * s j := by
  change (U.val * Q * U.valᵀ) i j = _
  rw [hU, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The two ordered third-degree Coulomb contributions before electronic
averaging, evaluated in the same pair of laboratory frames. -/
def cubicDipoleQuadrupoleAngularKernel
    (e : Spatial) (d₁ d₂ : Spatial) (Q₁ Q₂ : M) (p : SpatialSO3 × SpatialSO3) : ℝ :=
  coulombDipoleQuadrupoleBilinear e (toIsometry p.1 d₁) (rotateQuadrupole p.2 Q₂) -
    coulombDipoleQuadrupoleBilinear e (toIsometry p.2 d₂) (rotateQuadrupole p.1 Q₁)

private theorem cubicDipoleQuadrupoleAngularKernel_axial_halfTurn_sum
    (d₁ d₂ : Spatial) (Q₁ Q₂ : M) :
    cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0) d₁ d₂ Q₁ Q₂ (1, 1) +
      cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0) d₁ d₂ Q₁ Q₂ (1, saddleHalfTurn12) =
      9 * (d₁ 0 * Q₂ 0 0 - d₂ 0 * Q₁ 0 0) := by
  have hD (x : Spatial) (i : Fin 3) :
      toIsometry saddleHalfTurn12 x i = (![1, -1, -1] : Fin 3 → ℝ) i * x i :=
    toIsometry_apply_diagonal _ _ saddleHalfTurn12_val x i
  have hQ (Q : M) (i j : Fin 3) : rotateQuadrupole saddleHalfTurn12 Q i j =
      (![1, -1, -1] : Fin 3 → ℝ) i * Q i j * (![1, -1, -1] : Fin 3 → ℝ) j :=
    rotateQuadrupole_apply_diagonal _ _ saddleHalfTurn12_val Q i j
  have hOne (Q : M) : rotateQuadrupole (1 : SpatialSO3) Q = Q := by
    change ((1 : M) * Q * (1 : M)ᵀ) = Q
    simp
  simp only [cubicDipoleQuadrupoleAngularKernel, toIsometry_one, LinearIsometryEquiv.coe_one, id_eq, hOne,
    coulombDipoleQuadrupoleBilinear_firstAxis, hD, hQ]
  have h2 : (![1, -1, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  norm_num [h2]
  ring

open private rotateQuadrupole_mul from Isomerization.QuadrupoleAngularZeroExit in
private theorem cubicDipoleQuadrupoleAngularKernel_rotate_inputs
    (e : Spatial) (d₁ d₂ : Spatial) (Q₁ Q₂ : M) (U V A B : SpatialSO3) :
    cubicDipoleQuadrupoleAngularKernel e d₁ d₂ Q₁ Q₂ (U * A, V * B) =
      cubicDipoleQuadrupoleAngularKernel e (toIsometry A d₁) (toIsometry B d₂)
        (rotateQuadrupole A Q₁) (rotateQuadrupole B Q₂) (U, V) := by
  simp only [cubicDipoleQuadrupoleAngularKernel, toIsometry_mul, rotateQuadrupole_mul]
  rfl

open private rotateQuadrupole_mul from Isomerization.QuadrupoleAngularZeroExit in
private theorem cubicDipoleQuadrupoleAngularKernel_rotate_axis
    (e : Spatial) (d₁ d₂ : Spatial) (Q₁ Q₂ : M) (W U V : SpatialSO3) :
    cubicDipoleQuadrupoleAngularKernel (toIsometry W e) d₁ d₂ Q₁ Q₂ (W * U, W * V) =
      cubicDipoleQuadrupoleAngularKernel e d₁ d₂ Q₁ Q₂ (U, V) := by
  rw [cubicDipoleQuadrupoleAngularKernel, cubicDipoleQuadrupoleAngularKernel]
  change coulombDipoleQuadrupoleBilinear (toIsometry W e)
    ((toIsometry (W * U)) d₁) (rotateQuadrupole (W * V) Q₂) -
    coulombDipoleQuadrupoleBilinear (toIsometry W e)
      ((toIsometry (W * V)) d₂) (rotateQuadrupole (W * U) Q₁) = _
  rw [toIsometry_mul, toIsometry_mul, rotateQuadrupole_mul, rotateQuadrupole_mul]
  exact congrArg₂ (· - ·)
    (coulombDipoleQuadrupoleBilinear_common_rotation W e (toIsometry U d₁) (rotateQuadrupole V Q₂))
    (coulombDipoleQuadrupoleBilinear_common_rotation W e (toIsometry V d₂) (rotateQuadrupole U Q₁))

private theorem cubicDipoleQuadrupoleAngularKernel_halfTurn_difference_firstAxis
    (d₁ d₂ : Spatial) (Q₁ Q₂ : M) :
    let H := cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0) d₁ d₂ Q₁ Q₂
    H (1, 1) + H (1, saddleHalfTurn12) -
      H (1, saddleHalfTurn01) - H (1, saddleHalfTurn12 * saddleHalfTurn01) =
      -18 * Q₁ 0 0 * d₂ 0 := by
  intro H
  have hFirst := cubicDipoleQuadrupoleAngularKernel_axial_halfTurn_sum d₁ d₂ Q₁ Q₂
  have hSecond := cubicDipoleQuadrupoleAngularKernel_axial_halfTurn_sum d₁ (toIsometry saddleHalfTurn01 d₂)
    Q₁ (rotateQuadrupole saddleHalfTurn01 Q₂)
  have hOne (Q : M) : rotateQuadrupole (1 : SpatialSO3) Q = Q := by
    change ((1 : M) * Q * (1 : M)ᵀ) = Q
    simp
  have hRot (R : SpatialSO3) :
      H (1, R * saddleHalfTurn01) = cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0)
        d₁ (toIsometry saddleHalfTurn01 d₂) Q₁ (rotateQuadrupole saddleHalfTurn01 Q₂) (1, R) := by
    simpa only [H, mul_one, toIsometry_one, LinearIsometryEquiv.coe_one, id_eq, hOne] using
      cubicDipoleQuadrupoleAngularKernel_rotate_inputs (dipoleDirectionAxis 0)
        d₁ d₂ Q₁ Q₂ 1 R 1 saddleHalfTurn01
  rw [← hRot 1, ← hRot saddleHalfTurn12, one_mul] at hSecond
  rw [toIsometry_apply_diagonal _ _ saddleHalfTurn01_val,
    rotateQuadrupole_apply_diagonal _ _ saddleHalfTurn01_val] at hSecond
  norm_num at hSecond
  change H (1, 1) + H (1, saddleHalfTurn12) = _ at hFirst
  rw [sub_sub, hFirst, hSecond]
  ring

/-- Signed averaging over four proper orientations isolates the ordered
quadrupole–dipole test and cancels the opposite ordered term. -/
theorem exists_cubicDipoleQuadrupoleAngularKernel_axial_test
    (axis₀ d e : UnitSpatialSphere) :
    ∃ U V V₁ V₂ V₃ : SpatialSO3, ∀ d₁ d₂ Q₁ Q₂,
      let H := cubicDipoleQuadrupoleAngularKernel axis₀.val d₁ d₂ Q₁ Q₂
      H (U, V) + H (U, V₁) - H (U, V₂) - H (U, V₃) =
        -18 * ⟪d.val, Q₁.toEuclideanLin d.val⟫_ℝ * ⟪e.val, d₂⟫_ℝ := by
  let e₀ : UnitSpatialSphere := ⟨dipoleDirectionAxis 0,
    by simpa only [Metric.mem_sphere, dist_zero_right] using norm_dipoleDirectionAxis 0⟩
  obtain ⟨W, hW⟩ := axis_surjective e₀ axis₀
  obtain ⟨A, hA⟩ := axis_surjective d e₀
  obtain ⟨B, hB⟩ := axis_surjective e e₀
  have hW' : toIsometry W (dipoleDirectionAxis 0) = axis₀.val := congrArg Subtype.val hW
  have hA' : toIsometry A d.val = dipoleDirectionAxis 0 := congrArg Subtype.val hA
  have hB' : toIsometry B e.val = dipoleDirectionAxis 0 := congrArg Subtype.val hB
  refine ⟨W * A, W * B, W * (saddleHalfTurn12 * B), W * (saddleHalfTurn01 * B),
    W * ((saddleHalfTurn12 * saddleHalfTurn01) * B), fun d₁ d₂ Q₁ Q₂ => ?_⟩
  dsimp only
  have hQ : rotateQuadrupole A Q₁ 0 0 = ⟪d.val, Q₁.toEuclideanLin d.val⟫_ℝ := by
    rw [← toEuclideanLin_firstAxis (rotateQuadrupole A Q₁) 0]
    calc
      _ = ⟪dipoleDirectionAxis 0, (rotateQuadrupole A Q₁).toEuclideanLin (dipoleDirectionAxis 0)⟫_ℝ :=
        (EuclideanSpace.basisFun_inner (Fin 3) ℝ _ 0).symm
      _ = _ := by rw [← hA', rotateQuadrupole_toEuclideanLin_apply, (toIsometry A).inner_map_map]
  have hD : (toIsometry B d₂) 0 = ⟪e.val, d₂⟫_ℝ := by
    calc
      _ = ⟪dipoleDirectionAxis 0, toIsometry B d₂⟫_ℝ :=
        (EuclideanSpace.basisFun_inner (Fin 3) ℝ _ 0).symm
      _ = _ := by rw [← hB', (toIsometry B).inner_map_map]
  rw [← hW', cubicDipoleQuadrupoleAngularKernel_rotate_axis, cubicDipoleQuadrupoleAngularKernel_rotate_axis,
    cubicDipoleQuadrupoleAngularKernel_rotate_axis, cubicDipoleQuadrupoleAngularKernel_rotate_axis]
  have hInput (R : SpatialSO3) :
      cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0) d₁ d₂ Q₁ Q₂ (A, R * B) =
      cubicDipoleQuadrupoleAngularKernel (dipoleDirectionAxis 0) (toIsometry A d₁) (toIsometry B d₂)
        (rotateQuadrupole A Q₁) (rotateQuadrupole B Q₂) (1, R) := by
    simpa only [one_mul] using
      cubicDipoleQuadrupoleAngularKernel_rotate_inputs (dipoleDirectionAxis 0) d₁ d₂ Q₁ Q₂ 1 R A B
  have hInputOne := hInput 1
  rw [one_mul] at hInputOne
  rw [hInputOne, hInput saddleHalfTurn12, hInput saddleHalfTurn01,
    hInput (saddleHalfTurn12 * saddleHalfTurn01),
    cubicDipoleQuadrupoleAngularKernel_halfTurn_difference_firstAxis, hQ, hD]

end Isomerization
