import Isomerization.CoulombChargeRotations
import Isomerization.QuadrupoleAngularZeroExit

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def quadrupoleLabSource (e : Spatial) (Q : M) : M :=
  let v := WithLp.ofLp e
  let q := Q *ᵥ v
  let u := v ⬝ᵥ q
  ((210 * u - 30 * Q.trace) / 8) • spatialOuter e e +
    ((-30 * u + 6 * Q.trace) / 8) • 1 -
    (60 / 8 : ℝ) • (Matrix.vecMulVec q v + Matrix.vecMulVec v q) + (12 / 8 : ℝ) • Q

private def quadrupoleLabSourceMap (e : Spatial) : M →ₗ[ℝ] M where
  toFun := quadrupoleLabSource e
  map_add' A B := by
    ext i j
    simp only [quadrupoleLabSource, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.add_mulVec, dotProduct_add, Matrix.trace_add, Matrix.vecMulVec_apply,
      Pi.add_apply]
    ring
  map_smul' c A := by
    ext i j
    simp only [quadrupoleLabSource, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, Matrix.smul_mulVec, dotProduct_smul, Matrix.trace_smul,
      Matrix.vecMulVec_apply, Pi.smul_apply]
    ring

/-- The physical Coulomb pairing of the two traceless quadrupole tensors in a
fixed laboratory separation direction. -/
def coulombQuadrupoleBilinear (e : Spatial) : M →L[ℝ] M →L[ℝ] ℝ :=
  let L := LinearMap.mk₂ ℝ (fun Q R => Matrix.trace (quadrupoleLabSourceMap e Q * R))
    (fun A B R => by simp only [map_add, add_mul, Matrix.trace_add])
    (fun c Q R => by simp only [map_smul, Matrix.smul_mul, Matrix.trace_smul])
    (fun Q A B => by simp only [mul_add, Matrix.trace_add])
    (fun c Q R => by simp only [Matrix.mul_smul, Matrix.trace_smul])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

private theorem coulombQuadrupoleBilinear_apply (e : Spatial) (Q R : M) :
    coulombQuadrupoleBilinear e Q R = Matrix.trace (quadrupoleLabSourceMap e Q * R) := rfl

private theorem spatial_coordinate_dot (x y : Spatial) :
    WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private theorem quadrupoleLabSourceMap_one (e : Spatial) (he : ‖e‖ = 1) :
    quadrupoleLabSourceMap e 1 = 0 := by
  ext i j
  change quadrupoleLabSource e 1 i j = 0
  simp only [quadrupoleLabSource, Matrix.one_mulVec, spatial_coordinate_dot, real_inner_self_eq_norm_sq,
    he, one_pow, Matrix.trace_one, Fintype.card_fin, spatialOuter, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem quadrupoleLabSourceMap_outer (e x : Spatial) :
    quadrupoleLabSourceMap e (spatialOuter x x) = coulombQuadrupoleSourceTensor e x := by
  ext i j
  change quadrupoleLabSource e (spatialOuter x x) i j = coulombQuadrupoleSourceTensor e x i j
  simp only [quadrupoleLabSource, coulombQuadrupoleSourceTensor, spatialOuter,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, Matrix.trace_vecMulVec,
    spatial_coordinate_dot, real_inner_self_eq_norm_sq, real_inner_comm x e, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.smul_apply]
  ring

/-- The (2,2) bidegree alone depends on the traceless second moments.
This identity holds even when instantaneous dipoles are present. -/
theorem chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) :
    chargeCrossSum q r (fun i j => coulombQuadrupolePairKernel e (x i) (y j)) =
      coulombQuadrupoleBilinear e (chargeQuadrupoleTensor q x) (chargeQuadrupoleTensor r y) := by
  rw [chargeCrossSum_quadrupolePairKernel_eq_trace q r x y e he, coulombQuadrupoleBilinear_apply]
  unfold chargeQuadrupoleTensor
  simp only [map_sub, map_smul, map_sum,
    quadrupoleLabSourceMap_one e he, smul_zero, sub_zero, quadrupoleLabSourceMap_outer]

/-- The exact fourth homogeneous charge coefficient is bilinear in the
two physical traceless quadrupoles when both dipoles vanish. -/
theorem chargeCrossSum_quartic_eq_quadrupoleBilinear
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 4) =
      coulombQuadrupoleBilinear e (chargeQuadrupoleTensor q x) (chargeQuadrupoleTensor r y) := by
  rw [chargeCrossSum_quartic_of_neutral_of_zero_dipoles q r x y e hq hr hx hy]
  exact chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear q r x y e he

/-- The exact fourth homogeneous Coulomb charge sum along independently rotated
neutral finite fragments with zero dipoles. -/
def chargeQuarticOrientation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (U : SpatialSO3 × SpatialSO3) : ℝ :=
  chargeCrossSum q r (fun i j => coulombMultipoleCoeff e
    (SpatialSO3.toIsometry U.2 (y j) - SpatialSO3.toIsometry U.1 (x i)) 4)

private theorem chargeQuarticOrientation_eq_joint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeQuarticOrientation q r x y e =
      SpatialSO3.jointQuadrupoleAngular (coulombQuadrupoleBilinear e)
        (fun _ : Unit => chargeQuadrupoleTensor q x) (fun _ : Unit => chargeQuadrupoleTensor r y) := by
  funext U
  have hx' : chargeDipole q (fun i => SpatialSO3.toIsometry U.1 (x i)) = 0 := by
    rw [SpatialSO3.chargeDipole_rotate, hx, map_zero]
  have hy' : chargeDipole r (fun i => SpatialSO3.toIsometry U.2 (y i)) = 0 := by
    rw [SpatialSO3.chargeDipole_rotate, hy, map_zero]
  rw [chargeQuarticOrientation, chargeCrossSum_quartic_eq_quadrupoleBilinear _ _ _ _ _ he hq hr
    hx' hy', SpatialSO3.chargeQuadrupoleTensor_rotate, SpatialSO3.chargeQuadrupoleTensor_rotate,
    SpatialSO3.jointQuadrupoleAngular, Fintype.sum_unique]
  rfl

/-- A short rotation arc from a degenerate zero of the actual neutral quartic
Coulomb coefficient. The given negative next-order margin persists along the
arc, whose endpoint has strictly negative quartic coefficient. -/
theorem exists_negativeArc_of_chargeQuarticOrientation_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (U : SpatialSO3 × SpatialSO3) (margin : SpatialSO3 × SpatialSO3 → ℝ)
    (hMargin : Continuous margin) (hB₀ : margin U < 0)
    (hH₀ : chargeQuarticOrientation q r x y e U = 0)
    (hNonzero : ∃ V, chargeQuarticOrientation q r x y e V ≠ 0) :
    ∃ V, ∃ p : Path U V, (∀ t, chargeQuarticOrientation q r x y e (p t) ≤ 0) ∧
      chargeQuarticOrientation q r x y e V < 0 ∧ ∀ t, margin (p t) < 0 := by
  rw [chargeQuarticOrientation_eq_joint q r x y e he hq hr hx hy] at hH₀ hNonzero ⊢
  exact SpatialSO3.exists_negativeArc_of_jointQuadrupoleAngular_zero _ _ _
    (fun _ => SpatialSO3.transpose_chargeQuadrupoleTensor q x)
    (fun _ => SpatialSO3.trace_chargeQuadrupoleTensor q x)
    (fun _ => SpatialSO3.transpose_chargeQuadrupoleTensor r y)
    (fun _ => SpatialSO3.trace_chargeQuadrupoleTensor r y)
    U margin hMargin hB₀ hH₀ hNonzero

end Isomerization
