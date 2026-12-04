import Isomerization.FragmentTranslationCoulombPullback

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

private theorem fragmentBlockDisplacement_add_smul (v w : FragmentDisplacements A) (s : ℝ) (a : A) :
    fragmentBlockDisplacement (v + s • w) a =
      fragmentBlockDisplacement v a + s • fragmentBlockDisplacement w a := by
  ext k
  rfl

private theorem fragmentBlockDisplacement_basis [DecidableEq A] (a b : A) (k : Fin 3) :
    fragmentBlockDisplacement (EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k)) b =
      if b = a then EuclideanSpace.basisFun (Fin 3) ℝ k else 0 := by
  classical
  by_cases h : b = a
  · subst b
    ext j
    simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  · ext j
    simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, h]

private theorem fragmentTranslationMap_along_block_axis (r : ℝ) (c : A → Spatial)
    (v : FragmentDisplacements A) (a : A) (k : Fin 3) (z : Spatial) (s : ℝ) :
    fragmentTranslationMap r c
      (fun b => fragmentBlockDisplacement (v + s • EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k)) b) z =
    fragmentTranslationMap r c (fragmentBlockDisplacement v) z +
      s • (fragmentTranslationCutoff r (c a) z • EuclideanSpace.basisFun (Fin 3) ℝ k) := by
  classical
  let u := EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k)
  have hSum : (∑ b, fragmentTranslationCutoff r (c b) z • (s • fragmentBlockDisplacement u b)) =
      s • (fragmentTranslationCutoff r (c a) z • EuclideanSpace.basisFun (Fin 3) ℝ k) := by
    rw [Finset.sum_eq_single a]
    · rw [show u = EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k) from rfl,
        fragmentBlockDisplacement_basis, if_pos rfl, smul_comm]
    · intro b _ hb
      rw [show u = EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k) from rfl,
        fragmentBlockDisplacement_basis, if_neg hb, smul_zero, smul_zero]
    · simp
  change fragmentTranslationMap r c (fun b => fragmentBlockDisplacement (v + s • u) b) z = _
  simp only [fragmentTranslationMap, fragmentBlockDisplacement_add_smul, smul_add, Finset.sum_add_distrib, hSum]
  abel

private theorem radialCoulombForceFirst_direction_smul (x u : Spatial) (c : ℝ) :
    radialCoulombForceFirst (c • u) x = c ^ 2 * radialCoulombForceFirst u x := by
  simp only [radialCoulombForceFirst, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem sum_radialCoulombForceFirst_basis {x : Spatial} (hx : x ≠ 0) :
    ∑ k : Fin 3, radialCoulombForceFirst (EuclideanSpace.basisFun (Fin 3) ℝ k) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hInner (k : Fin 3) : ⟪b k, x⟫_ℝ = x k := (b.repr_apply_apply x k).symm
  have hNorm : ‖x‖ ^ 2 = ∑ k : Fin 3, x k ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change ∑ k, radialCoulombForceFirst (b k) x = _
  simp only [radialCoulombForceFirst, hInner, b.orthonormal.norm_eq_one, one_pow, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hNorm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zpow_neg]
  field_simp [norm_ne_zero_iff.mpr hx]
  norm_num

/-- The exact pullback of a single Coulomb pair has zero displacement trace.
The inner sum is over the three coordinate second derivatives of one
fragment block. -/
theorem sum_iteratedDeriv_two_fragmentTranslationInvDistance_blocks
    (r : ℝ) (c : A → Spatial) (v : FragmentDisplacements A) (z w : Spatial)
    (h : fragmentTranslationMap r c (fragmentBlockDisplacement v) z ≠
      fragmentTranslationMap r c (fragmentBlockDisplacement v) w) :
    ∑ a : A, ∑ k : Fin 3, iteratedDeriv 2 (fun t : ℝ =>
      fragmentTranslationInvDistance r c
        (fragmentBlockDisplacement (v + t • EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k))) z w) 0 = 0 := by
  let X := fragmentTranslationMap r c (fragmentBlockDisplacement v) z -
    fragmentTranslationMap r c (fragmentBlockDisplacement v) w
  have hX : X ≠ 0 := sub_ne_zero.mpr h
  apply Finset.sum_eq_zero
  intro a _
  let C := fragmentTranslationCutoff r (c a) z - fragmentTranslationCutoff r (c a) w
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hPair (k : Fin 3) : (fun t : ℝ => fragmentTranslationInvDistance r c
        (fragmentBlockDisplacement (v + t • EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k))) z w) =
      fun t => ‖X + t • (C • b k)‖⁻¹ := by
    funext t
    rw [fragmentTranslationInvDistance, invDistance, dist_eq_norm, fragmentTranslationMap_along_block_axis,
      fragmentTranslationMap_along_block_axis, show C = _ from rfl, sub_smul, smul_sub]
    congr 2
    dsimp only [X, b]
    abel
  have hAxis (k : Fin 3) : iteratedDeriv 2 (fun t : ℝ => fragmentTranslationInvDistance r c
        (fragmentBlockDisplacement (v + t • EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k))) z w) 0 =
      C ^ 2 * radialCoulombForceFirst (b k) X := by
    rw [hPair]
    have hD := (iteratedDeriv_inverseNorm_radialLine (C • b k) X (t := 0)
      (by simpa only [zero_smul, add_zero] using hX)).1
    simpa only [zero_smul, add_zero, radialCoulombForceFirst_direction_smul] using hD
  simp only [hAxis, ← Finset.mul_sum, b, sum_radialCoulombForceFirst_basis hX, mul_zero]

end Isomerization

