import Isomerization.CoulombChargeRotations

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def quadrupoleApply (e : Spatial) : M →L[ℝ] Spatial :=
  (show M →ₗ[ℝ] Spatial from {
    toFun := fun Q => Q.toEuclideanLin e
    map_add' := fun Q R => by simp only [map_add, LinearMap.add_apply]
    map_smul' := fun c Q => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
  }).toContinuousLinearMap

/-- The physical mixed dipole--quadrupole Coulomb pairing for a unit
laboratory separation direction. -/
def coulombDipoleQuadrupoleBilinear (e : Spatial) : Spatial →L[ℝ] M →L[ℝ] ℝ :=
  let innerMap : Spatial →L[ℝ] Spatial →L[ℝ] ℝ := innerSL ℝ
  let L := (-3 : ℝ) • innerMap + (15 / 2 : ℝ) • ((innerMap e).smulRight (innerMap e))
  (L.flip.comp (quadrupoleApply e)).flip

theorem coulombDipoleQuadrupoleBilinear_apply (e d : Spatial) (Q : M) :
    coulombDipoleQuadrupoleBilinear e d Q =
      -3 * ⟪d, Q.toEuclideanLin e⟫_ℝ + (15 / 2) * ⟪e, d⟫_ℝ * ⟪e, Q.toEuclideanLin e⟫_ℝ := by
  change -3 * ⟪d, Q.toEuclideanLin e⟫_ℝ + (15 / 2) * (⟪e, d⟫_ℝ * ⟪e, Q.toEuclideanLin e⟫_ℝ) = _
  ring

private def rankOneQuadrupole (x : Spatial) : M :=
  spatialOuter x x - (‖x‖ ^ 2 / 3) • 1

private theorem spatialOuter_toEuclideanLin (y e : Spatial) :
    (spatialOuter y y).toEuclideanLin e = ⟪e, y⟫_ℝ • y := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change WithLp.ofLp ((spatialOuter y y).toEuclideanLin e) = _
  rw [Matrix.ofLp_toEuclideanLin_apply, spatialOuter, Matrix.vecMulVec_mulVec]
  have h : WithLp.ofLp y ⬝ᵥ WithLp.ofLp e = ⟪e, y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [h]
  rw [op_smul_eq_smul]
  rfl

private theorem one_toEuclideanLin_apply (e : Spatial) : (1 : M).toEuclideanLin e = e := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  change WithLp.ofLp ((1 : M).toEuclideanLin e) = WithLp.ofLp e
  rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.one_mulVec]

private theorem rankOneQuadrupole_toEuclideanLin (e y : Spatial) :
    (rankOneQuadrupole y).toEuclideanLin e = ⟪e, y⟫_ℝ • y - (‖y‖ ^ 2 / 3) • e := by
  simp only [rankOneQuadrupole, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    spatialOuter_toEuclideanLin, one_toEuclideanLin_apply]

theorem coulombMultipoleCoeff_three (e w : Spatial) :
    coulombMultipoleCoeff e w 3 = (3 * ⟪e, w⟫_ℝ * ‖w‖ ^ 2 - 5 * ⟪e, w⟫_ℝ ^ 3) / 2 := rfl

private theorem coulombMultipoleCoeff_three_bidegrees (e x y : Spatial) (he : ‖e‖ = 1) :
    coulombMultipoleCoeff e (y - x) 3 =
      (coulombMultipoleCoeff e y 3 + -coulombMultipoleCoeff e x 3) +
        (coulombDipoleQuadrupoleBilinear e x (rankOneQuadrupole y) +
          -coulombDipoleQuadrupoleBilinear e y (rankOneQuadrupole x)) := by
  simp only [coulombMultipoleCoeff_three, coulombDipoleQuadrupoleBilinear_apply,
    rankOneQuadrupole_toEuclideanLin, inner_sub_right, real_inner_smul_right, norm_sub_sq_real,
    real_inner_self_eq_norm_sq, he, one_pow]
  rw [real_inner_comm x e, real_inner_comm y e, real_inner_comm y x]
  ring

private theorem chargeQuadrupoleTensor_eq_sum_rankOne {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) : chargeQuadrupoleTensor q x = ∑ i, q i • rankOneQuadrupole (x i) := by
  simp only [chargeQuadrupoleTensor, rankOneQuadrupole, Matrix.trace_sum, Matrix.trace_smul,
    trace_spatialOuter, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, smul_sub, smul_eq_mul, smul_smul]
  rw [← Finset.sum_smul, Finset.sum_div]
  have h : ∑ i, q i * ‖x i‖ ^ 2 / 3 = ∑ i, q i * (‖x i‖ ^ 2 / 3) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]

private theorem chargeCrossSum_bilinear {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (q : ι → ℝ) (r : κ → ℝ) (x : ι → E) (y : κ → F) :
    chargeCrossSum q r (fun i j => L (x i) (y j)) = L (∑ i, q i • x i) (∑ j, r j • y j) := by
  simp only [chargeCrossSum, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem chargeCrossSum_neg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (K : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => -K i j) = -chargeCrossSum q r K := by
  simp only [chargeCrossSum, mul_neg, Finset.sum_neg_distrib]

/-- On neutral signed charge lists the exact third Coulomb coefficient is
the sum of the two mixed dipole--quadrupole bidegrees. -/
theorem chargeCrossSum_cubic_of_neutral {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 3) =
      coulombDipoleQuadrupoleBilinear e (chargeDipole q x) (chargeQuadrupoleTensor r y) -
        coulombDipoleQuadrupoleBilinear e (chargeDipole r y) (chargeQuadrupoleTensor q x) := by
  simp_rw [coulombMultipoleCoeff_three_bidegrees e _ _ he, chargeCrossSum_add, chargeCrossSum_neg]
  rw [chargeCrossSum_right, chargeCrossSum_left, hq, hr, zero_mul, mul_zero, neg_zero, add_zero, zero_add]
  let L := coulombDipoleQuadrupoleBilinear e
  change chargeCrossSum q r (fun i j => L (x i) (rankOneQuadrupole (y j))) +
    -chargeCrossSum q r (fun i j => L.flip (rankOneQuadrupole (x i)) (y j)) = _
  rw [chargeCrossSum_bilinear, chargeCrossSum_bilinear, ← chargeQuadrupoleTensor_eq_sum_rankOne,
    ← chargeQuadrupoleTensor_eq_sum_rankOne]
  rfl

end Isomerization
