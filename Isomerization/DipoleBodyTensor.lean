import Isomerization.GroundDipoleDirectionField
import Isomerization.QuadrupoleSaddleFibre

open scoped BigOperators InnerProductSpace Matrix

noncomputable section

namespace Isomerization

/-- A coordinate isometry putting the requested Cartesian component first. -/
def dipoleBodyCoordinateSwap (i : Fin 3) : Spatial ≃ₗᵢ[ℝ] Spatial :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)

@[simp] theorem dipoleBodyCoordinateSwap_apply_zero (i : Fin 3) (u : Spatial) :
    dipoleBodyCoordinateSwap i u 0 = u i := by
  change u ((Equiv.swap 0 i).symm 0) = u i
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

/-- The half-turn around the first Cartesian coordinate. -/
def dipoleBodyHalfTurn : Spatial ≃ₗᵢ[ℝ] Spatial := SpatialSO3.toIsometry SpatialSO3.saddleHalfTurn12

theorem dipoleBodyHalfTurn_apply (u : Spatial) (i : Fin 3) :
    dipoleBodyHalfTurn u i = (![1, -1, -1] : Fin 3 → ℝ) i * u i := by
  rw [dipoleBodyHalfTurn, SpatialSO3.toIsometry_apply, SpatialSO3.saddleHalfTurn12_val]
  change WithLp.ofLp ((Matrix.diagonal _).toEuclideanLin u) i = _
  rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_diagonal]
  rfl

private theorem dipoleBodyInner (u v : Spatial) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rfl

/-- Two physical coefficients at the first axis isolate the product of the
two first body coordinates. The terms in the perpendicular plane cancel. -/
theorem dipoleDipoleCoefficient_add_halfTurn (u v : Spatial) :
    dipoleDipoleCoefficient (dipoleDirectionAxis 0) u v +
      dipoleDipoleCoefficient (dipoleDirectionAxis 0) u (dipoleBodyHalfTurn v) =
        -4 * u 0 * v 0 := by
  simp only [dipoleDipoleCoefficient, dipoleDirectionAxis, EuclideanSpace.basisFun_inner,
    dipoleBodyInner, Fin.sum_univ_three, dipoleBodyHalfTurn_apply]
  have h₂ : (![1, -1, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  norm_num [h₂]
  ring

/-- Any Cartesian product of the two body dipoles is a linear combination of
two actual dipole interactions at the same fixed separation direction. -/
theorem dipoleDipoleCoefficient_add_halfTurn_swap (u v : Spatial) (i j : Fin 3) :
    dipoleDipoleCoefficient (dipoleDirectionAxis 0) (dipoleBodyCoordinateSwap i u) (dipoleBodyCoordinateSwap j v) +
      dipoleDipoleCoefficient (dipoleDirectionAxis 0) (dipoleBodyCoordinateSwap i u)
        (dipoleBodyHalfTurn (dipoleBodyCoordinateSwap j v)) = -4 * u i * v j := by
  simpa only [dipoleBodyCoordinateSwap_apply_zero] using
    dipoleDipoleCoefficient_add_halfTurn (dipoleBodyCoordinateSwap i u) (dipoleBodyCoordinateSwap j v)

/-- In independent orientations the dipole kernel is a finite bilinear sum
in the fixed body coordinates, with physical coefficients on the axes. -/
theorem dipoleDipoleCoefficient_body_tensor (e : Spatial) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u v : Spatial) :
    dipoleDipoleCoefficient e (A u) (B v) =
      ∑ i, ∑ j, dipoleDipoleCoefficient e (A (dipoleDirectionAxis i)) (B (dipoleDirectionAxis j)) *
        u i * v j := by
  have hVec (x : Spatial) : ∑ i, x i • dipoleDirectionAxis i = x := by
    simpa only [dipoleDirectionAxis, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hMap (U : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Spatial) :
      ∑ i, x i • U (dipoleDirectionAxis i) = U x := by
    calc
      _ = U (∑ i, x i • dipoleDirectionAxis i) := by simp only [map_sum, map_smul]
      _ = _ := congrArg U (hVec x)
  have hProd (p q : Fin 3 → ℝ) : (∑ i, p i) * (∑ j, q j) = ∑ i, ∑ j, p i * q j := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hInner : ⟪∑ i, u i • A (dipoleDirectionAxis i), ∑ j, v j • B (dipoleDirectionAxis j)⟫_ℝ =
      ∑ i, ∑ j, v j * (u i * ⟪A (dipoleDirectionAxis i), B (dipoleDirectionAxis j)⟫_ℝ) := by
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [← hMap A u, ← hMap B v]
  simp only [dipoleDipoleCoefficient, hInner, inner_sum, real_inner_smul_right]
  rw [mul_assoc (3 : ℝ), hProd]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Isomerization
