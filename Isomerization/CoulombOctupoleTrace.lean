import Isomerization.CoulombQuadrupoleTrace

open scoped BigOperators InnerProductSpace Matrix

noncomputable section
namespace Isomerization

/-- The degree-five coefficient for a single displacement. -/
theorem coulombMultipoleCoeff_five (e w : Spatial) :
    coulombMultipoleCoeff e w 5 =
      (-63 * ⟪e, w⟫_ℝ ^ 5 + 70 * ⟪e, w⟫_ℝ ^ 3 * ‖w‖ ^ 2 -
        15 * ⟪e, w⟫_ℝ * (‖w‖ ^ 2)^2) / 8 := rfl

private def coulombQuinticDipoleFactor (e x : Spatial) : Spatial :=
  ((-315 * ⟪e, x⟫_ℝ ^ 4 + 210 * ⟪e, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 - 15 * (‖x‖ ^ 2)^2) / 8) • e +
    ((140 * ⟪e, x⟫_ℝ ^ 3 - 60 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / 8) • x

/-- The term cubic in the source displacement and quadratic in the target. -/
def coulombOctupoleQuadrupolePairKernel (e x y : Spatial) : ℝ :=
  ((630 * ⟪e, x⟫_ℝ ^ 3 - 210 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) * ⟪e, y⟫_ℝ ^ 2 +
    (-70 * ⟪e, x⟫_ℝ ^ 3 + 30 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) * ‖y‖ ^ 2 +
    (-420 * ⟪e, x⟫_ℝ ^ 2 + 60 * ‖x‖ ^ 2) * ⟪x, y⟫_ℝ * ⟪e, y⟫_ℝ +
    60 * ⟪e, x⟫_ℝ * ⟪x, y⟫_ℝ ^ 2) / 8

private theorem coulombMultipoleCoeff_five_bidegrees (e x y : Spatial) :
    coulombMultipoleCoeff e (y - x) 5 =
      (coulombMultipoleCoeff e y 5 - coulombMultipoleCoeff e x 5) +
        (⟪y, coulombQuinticDipoleFactor e x⟫_ℝ - ⟪x, coulombQuinticDipoleFactor e y⟫_ℝ) +
          (coulombOctupoleQuadrupolePairKernel e x y - coulombOctupoleQuadrupolePairKernel e y x) := by
  simp only [coulombMultipoleCoeff_five, coulombQuinticDipoleFactor,
    coulombOctupoleQuadrupolePairKernel]
  rw [inner_sub_right, norm_sub_sq_real]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm y x, real_inner_comm x e, real_inner_comm y e]
  ring

private theorem chargeCrossSum_sub_quintic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (K L : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => K i j - L i j) = chargeCrossSum q r K - chargeCrossSum q r L := by
  simp only [chargeCrossSum, mul_sub, Finset.sum_sub_distrib]

private theorem chargeCrossSum_swap_quintic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (K : κ → ι → ℝ) :
    chargeCrossSum q r (fun i j => K j i) = chargeCrossSum r q K := by
  unfold chargeCrossSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (q i) (r j)]

/-- Neutrality and zero dipoles leave precisely the two mixed bidegrees
of the fifth homogeneous Coulomb coefficient, with opposite signs. -/
theorem chargeCrossSum_quintic_of_neutral_of_zero_dipoles
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 5) =
      chargeCrossSum q r (fun i j => coulombOctupoleQuadrupolePairKernel e (x i) (y j)) -
        chargeCrossSum r q (fun j i => coulombOctupoleQuadrupolePairKernel e (y j) (x i)) := by
  simp_rw [coulombMultipoleCoeff_five_bidegrees, chargeCrossSum_add, chargeCrossSum_sub_quintic]
  rw [chargeCrossSum_left, chargeCrossSum_right, chargeCrossSum_inner,
    chargeCrossSum_swap_quintic q r (fun j i => ⟪y j, coulombQuinticDipoleFactor e (x i)⟫_ℝ),
    chargeCrossSum_inner, chargeCrossSum_swap_quintic q r
      (fun j i => coulombOctupoleQuadrupolePairKernel e (y j) (x i))]
  simp [hq, hr, hx, hy]

/-- The source cubic moment acts by a traceless symmetric matrix on
the target's quadratic moment. -/
def coulombOctupoleSourceTensor (e x : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((630 * ⟪e, x⟫_ℝ ^ 3 - 210 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / 8) • spatialOuter e e +
    ((-70 * ⟪e, x⟫_ℝ ^ 3 + 30 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / 8) • 1 +
    ((-210 * ⟪e, x⟫_ℝ ^ 2 + 30 * ‖x‖ ^ 2) / 8) • (spatialOuter x e + spatialOuter e x) +
    ((60 * ⟪e, x⟫_ℝ) / 8) • spatialOuter x x

theorem trace_coulombOctupoleSourceTensor (e x : Spatial) (he : ‖e‖ = 1) :
    Matrix.trace (coulombOctupoleSourceTensor e x) = 0 := by
  simp only [coulombOctupoleSourceTensor, Matrix.trace_add, Matrix.trace_smul,
    trace_spatialOuter, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, real_inner_self_eq_norm_sq,
    real_inner_comm x e, he, one_pow]
  push_cast
  ring

private theorem trace_spatialOuter_mul_octupole (x y z : Spatial) :
    Matrix.trace (spatialOuter x y * spatialOuter z z) = ⟪y, z⟫_ℝ * ⟪x, z⟫_ℝ := by
  have hDot (a b : Spatial) : WithLp.ofLp a ⬝ᵥ WithLp.ofLp b = ⟪a, b⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  unfold spatialOuter
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, hDot, hDot,
    smul_eq_mul]

theorem coulombOctupoleQuadrupolePairKernel_eq_trace (e x y : Spatial) :
    coulombOctupoleQuadrupolePairKernel e x y =
      Matrix.trace (coulombOctupoleSourceTensor e x * spatialOuter y y) := by
  simp only [coulombOctupoleQuadrupolePairKernel, coulombOctupoleSourceTensor, add_mul,
    smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    one_mul, trace_spatialOuter, trace_spatialOuter_mul_octupole, real_inner_self_eq_norm_sq]
  ring

/-- The full bidegree (3,2) charge sum pairs the source moment matrix
with the physical traceless target quadrupole. -/
theorem chargeCrossSum_octupoleQuadrupolePairKernel_eq_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → ℝ) (r : κ → ℝ)
    (x : ι → Spatial) (y : κ → Spatial) (e : Spatial) (he : ‖e‖ = 1) :
    chargeCrossSum q r (fun i j => coulombOctupoleQuadrupolePairKernel e (x i) (y j)) =
      Matrix.trace ((∑ i, q i • coulombOctupoleSourceTensor e (x i)) * chargeQuadrupoleTensor r y) := by
  let S := ∑ i, q i • coulombOctupoleSourceTensor e (x i)
  let M := ∑ j, r j • spatialOuter (y j) (y j)
  have hTrace : Matrix.trace S = 0 := by
    simp only [S, Matrix.trace_sum, Matrix.trace_smul, trace_coulombOctupoleSourceTensor e _ he,
      smul_zero, Finset.sum_const_zero]
  have hMain : chargeCrossSum q r (fun i j => coulombOctupoleQuadrupolePairKernel e (x i) (y j)) =
      Matrix.trace (S * M) := by
    simp only [chargeCrossSum, coulombOctupoleQuadrupolePairKernel_eq_trace,
      S, M, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [hMain]
  change Matrix.trace (S * M) = Matrix.trace (S * (M - (M.trace / 3) • 1))
  rw [mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul, hTrace, smul_zero, sub_zero]

/-- When the source has zero traceless quadrupole, the inverse-sixth
coefficient consists of the cubic-source and quadratic-target pairing. -/
theorem chargeCrossSum_quintic_eq_octupoleSource_trace
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hQuad : chargeQuadrupoleTensor q x = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 5) =
      Matrix.trace ((∑ i, q i • coulombOctupoleSourceTensor e (x i)) * chargeQuadrupoleTensor r y) := by
  rw [chargeCrossSum_quintic_of_neutral_of_zero_dipoles q r x y e hq hr hx hy,
    chargeCrossSum_octupoleQuadrupolePairKernel_eq_trace q r x y e he,
    chargeCrossSum_octupoleQuadrupolePairKernel_eq_trace r q y x e he,
    hQuad, mul_zero, Matrix.trace_zero, sub_zero]

end Isomerization
