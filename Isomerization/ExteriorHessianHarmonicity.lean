import Isomerization.ExteriorRadialHessian
import Isomerization.SpatialHessianMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The exterior extension of a harmonic homogeneous interior potential has
traceless spatial Hessian at each unit vector. -/
theorem trace_spatialHessianMatrix_exteriorHomogeneousPotential_unit (n : ℕ)
    {P : Spatial → ℝ} {x : Spatial} (hx : ‖x‖ = 1)
    (hHom : ∀ (y : Spatial) (t : ℝ), 0 < t → P (t • y) = t ^ n * P y)
    (hSmooth : ContDiffAt ℝ 2 P x) (hTrace : Matrix.trace (spatialHessianMatrix P x) = 0) :
    Matrix.trace (spatialHessianMatrix (exteriorHomogeneousPotential n P) x) = 0 := by
  let ℓ : ℤ := -(2 * (n : ℤ) + 1)
  let R (y : Spatial) := ‖y‖ ^ ℓ
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hxNe : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hR : ContDiffAt ℝ 2 R x := by
    have hRpow : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (ℓ : ℝ)) x :=
      (contDiffAt_norm ℝ hxNe).rpow_const_of_ne (norm_ne_zero_iff.mpr hxNe)
    simpa only [R, Real.rpow_intCast] using hRpow
  have hR₀ : R x = 1 := by simp only [R, hx, one_zpow]
  have hR₁ (u : Spatial) : fderiv ℝ R x u = (ℓ : ℝ) * ⟪x, u⟫_ℝ := by
    change fderiv ℝ (fun y : Spatial => ‖y‖ ^ ℓ) x u = _
    rw [fderiv_norm_zpow_unit ℓ hx]
    rfl
  have hR₂ (i : Fin 3) : fderiv ℝ (fderiv ℝ R) x (b i) (b i) =
      (ℓ : ℝ) * ((ℓ : ℝ) - 2) * ⟪x, b i⟫_ℝ ^ 2 + (ℓ : ℝ) := by
    have h := fderiv_fderiv_norm_zpow_unit_apply ℓ hx (b i) (b i)
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one] at h
    exact h.trans (by ring)
  have hSq : ∑ i, ⟪x, b i⟫_ℝ ^ 2 = 1 := (b.sum_sq_inner_left x).trans (by rw [hx, one_pow])
  have hRadialTrace : (∑ i, fderiv ℝ (fderiv ℝ R) x (b i) (b i)) = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
    simp_rw [hR₂]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hMixed : (∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ P x (b i)) = fderiv ℝ P x x := by
    have h := congrArg (fderiv ℝ P x) (b.sum_repr x)
    simpa only [map_sum, map_smul, smul_eq_mul, b.repr_apply_apply, real_inner_comm] using h
  have hEuler : fderiv ℝ P x x = (n : ℝ) * P x := by
    have h := euler_fderiv_of_zpow_homogeneous (k := (n : ℤ)) (hSmooth.differentiableAt (by norm_num))
      (fun t ht => by rw [zpow_natCast]; exact hHom x t ht)
    simpa only [Int.cast_natCast] using h
  have hPoint (i : Fin 3) : spatialHessianMatrix (exteriorHomogeneousPotential n P) x i i =
      spatialHessianMatrix P x i i + P x * fderiv ℝ (fderiv ℝ R) x (b i) (b i) +
        (2 * (ℓ : ℝ)) * (⟪x, b i⟫_ℝ * fderiv ℝ P x (b i)) := by
    change fderiv ℝ (fderiv ℝ (fun y => R y * P y)) x (b i) (b i) =
      fderiv ℝ (fderiv ℝ P) x (b i) (b i) + P x * fderiv ℝ (fderiv ℝ R) x (b i) (b i) +
        (2 * (ℓ : ℝ)) * (⟪x, b i⟫_ℝ * fderiv ℝ P x (b i))
    rw [fderiv_fderiv_mul_apply_of_contDiffAt hR hSmooth, hR₀, one_mul, hR₁]
    ring
  change (∑ i, spatialHessianMatrix (exteriorHomogeneousPotential n P) x i i) = 0
  simp_rw [hPoint]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    show (∑ i, spatialHessianMatrix P x i i) = 0 from hTrace, hRadialTrace, hMixed, hEuler]
  dsimp only [ℓ]
  push_cast
  ring

end Isomerization
