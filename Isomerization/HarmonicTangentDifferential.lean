import Isomerization.HarmonicCircularJet
import Isomerization.SpatialHessianDetSign
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open scoped BigOperators Matrix InnerProductSpace
open LinearMap

noncomputable section
namespace Isomerization

theorem hessian_trace_orthonormalBasis (H : Spatial → ℝ) (x : Spatial)
    (w : OrthonormalBasis (Fin 3) ℝ Spatial) :
    (∑ i, fderiv ℝ (fderiv ℝ H) x (w i) (w i)) = (spatialHessianMatrix H x).trace := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : LinearMap.BilinForm ℝ Spatial :=
    (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (fderiv ℝ H) x).toLinearMap
  let A := BilinForm.toMatrix e.toBasis L
  let B := BilinForm.toMatrix w.toBasis L
  let D := e.toBasis.toMatrix w.toBasis
  have hB : B = Dᵀ * A * D := (BilinForm.toMatrix_mul_basis_toMatrix _ _ _).symm
  have hD : D * Dᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (e.toMatrix_orthonormalBasis_mem_orthogonal w)
  have hEntry (b : OrthonormalBasis (Fin 3) ℝ Spatial) (i j : Fin 3) :
      BilinForm.toMatrix b.toBasis L i j = fderiv ℝ (fderiv ℝ H) x (b i) (b j) := by
    rw [BilinForm.toMatrix_apply]
    rfl
  have hTrace : B.trace = A.trace := by
    rw [hB, Matrix.trace_mul_comm, ← mul_assoc, hD, one_mul]
  simpa only [A, B, Matrix.trace, Matrix.diag, hEntry, spatialHessianMatrix] using hTrace

private theorem tangent_circle_surj (w : OrthonormalBasis (Fin 3) ℝ Spatial)
    (v : Spatial) (hv : ‖v‖ = 1) (hPerp : ⟪w 2, v⟫_ℝ = 0) :
    ∃ t : ℝ, v = Real.cos t • w 0 + Real.sin t • w 1 := by
  let q : ℂ := ⟨⟪w 0, v⟫_ℝ, ⟪w 1, v⟫_ℝ⟩
  have hSq := w.sum_sq_inner_right v
  rw [Fin.sum_univ_three, hv, one_pow, hPerp, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hSq
  have hNorm : ‖q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [Complex.sq_norm, Complex.normSq_apply, q, ← sq, one_pow] using hSq
  have hq : q ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne one_ne_zero)
  have hRep := w.sum_repr' v
  rw [Fin.sum_univ_three, hPerp, zero_smul, add_zero] at hRep
  refine ⟨q.arg, ?_⟩
  rw [Complex.cos_arg hq, Complex.sin_arg, hNorm, div_one, div_one]
  exact hRep.symm

private theorem value_axis_invariant {H : Spatial → ℝ} (hDiff : Differentiable ℝ H)
    {z : Spatial} (hAxis : ∀ u, fderiv ℝ H u z = 0) (u : Spatial) (s : ℝ) :
    H (u + s • z) = H u := by
  let g (t : ℝ) := H (u + t • z)
  have h (t : ℝ) : HasDerivAt g 0 t := by
    have hLine : HasDerivAt (fun t : ℝ => u + t • z) z t := by
      simpa only [one_smul] using (((hasDerivAt_id t).smul_const z).const_add u)
    simpa only [hAxis] using (hDiff (u + t • z)).hasFDerivAt.comp_hasDerivAt t hLine
  simpa only [g, zero_smul, add_zero] using
    is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s 0

/-- A nonzero positive-degree harmonic leading term invariant in the radial
direction has uniformly nonvanishing differential on the tangent unit circle. -/
theorem harmonic_first_differential_lower_bound_on_tangent
    {H : Spatial → ℝ} (z : UnitSpatialSphere) {k : ℕ} (hk : 0 < k)
    (hSmooth : ContDiff ℝ 2 H) (hNonzero : H ≠ 0)
    (hHom : ∀ (u : Spatial) (t : ℝ), H (t • u) = t^k * H u)
    (hEuler : ∀ u, fderiv ℝ H u u = (k : ℝ) * H u)
    (hHarm : ∀ u, (spatialHessianMatrix H u).trace = 0)
    (hAxis : ∀ u, fderiv ℝ H u z.val = 0) :
    ∃ c > 0, ∀ v : Spatial, ‖v‖ = 1 → ⟪z.val, v⟫_ℝ = 0 → c ≤ ‖fderiv ℝ H v‖ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨U, hU⟩ := SpatialSO3.axis_surjective SpatialSO3.thirdAxis z
  let w := e.map (SpatialSO3.toIsometry U)
  have hw₂ : w 2 = z.val := by
    change SpatialSO3.toIsometry U (e 2) = _
    rw [show e 2 = EuclideanSpace.single (2 : Fin 3) 1 from EuclideanSpace.basisFun_apply (Fin 3) ℝ 2]
    exact congrArg Subtype.val hU
  have hNorm : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hDiff : Differentiable ℝ H := hSmooth.differentiable (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, H u ≠ 0 := by
    by_contra! h
    exact hNonzero (funext h)
  let p := u - ⟪z.val, u⟫_ℝ • z.val
  have hPerpP : ⟪z.val, p⟫_ℝ = 0 := by
    simp only [p, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hNorm, one_pow, mul_one, sub_self]
  have hP : H p ≠ 0 := by
    rw [show p = u + (-⟪z.val, u⟫_ℝ) • z.val by simp only [p, neg_smul, sub_eq_add_neg]]
    rwa [value_axis_invariant hDiff hAxis]
  have hP₀ : p ≠ 0 := by
    have h0 : H 0 = 0 := by simpa only [zero_smul, zero_pow hk.ne', zero_mul] using hHom p 0
    exact fun h => hP (h ▸ h0)
  let v := ‖p‖⁻¹ • p
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖p‖⁻¹ • p from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hP₀)]
  have hvOrth : ⟪w 2, v⟫_ℝ = 0 := by simp only [hw₂, v, real_inner_smul_right, hPerpP, mul_zero]
  have hvNonzero : H v ≠ 0 := by
    rw [show v = ‖p‖⁻¹ • p from rfl, hHom]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hP₀))) hP
  obtain ⟨s, hs⟩ := tangent_circle_surj w v hv hvOrth
  let γ (t : ℝ) := Real.cos t • w 0 + Real.sin t • w 1
  let η (t : ℝ) := -Real.sin t • w 0 + Real.cos t • w 1
  have hPlane (u : Spatial) :
      fderiv ℝ (fderiv ℝ H) u (w 0) (w 0) + fderiv ℝ (fderiv ℝ H) u (w 1) (w 1) = 0 := by
    have hTrace := hessian_trace_orthonormalBasis H u w
    have hAxial : fderiv ℝ (fderiv ℝ H) u z.val z.val = 0 := by
      have hSmooth' := (hSmooth.fderiv_right
        (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
      have hEval := (hSmooth' u).hasFDerivAt.clm_apply (hasFDerivAt_const z.val u)
      have hZero : (fun x => fderiv ℝ H x z.val) = fun _ => 0 := funext hAxis
      rw [hZero] at hEval
      have hDeriv := congrArg (fun L : Spatial →L[ℝ] ℝ => L z.val)
        (hEval.unique (hasFDerivAt_const (0 : ℝ) u))
      simpa only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_zero, zero_add] using hDeriv
    rwa [Fin.sum_univ_three, hw₂, hAxial, add_zero, hHarm] at hTrace
  have hOrth : ⟪w 0, w 1⟫_ℝ = 0 := w.orthonormal.inner_eq_zero (by decide)
  have hW₀ := w.orthonormal.norm_eq_one 0
  have hW₁ := w.orthonormal.norm_eq_one 1
  have hConst (t : ℝ) := harmonicHomogeneousCircle_first_jet_norm_sq H (k : ℝ)
    (w 0) (w 1) hW₀ hW₁ hOrth hSmooth (fun x _ => hEuler x) hPlane t
  let c : ℝ := |(k : ℝ) * H v| / 2
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨c, half_pos (abs_pos.mpr (mul_ne_zero hk' hvNonzero)), ?_⟩
  intro a ha hPerp
  obtain ⟨t, ht⟩ := tangent_circle_surj w a ha (by simpa only [hw₂] using hPerp)
  have hγ : ‖γ t‖ = 1 := by rw [← show a = γ t from ht]; exact ha
  have hη : ‖η t‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa only [η, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hW₀, hW₁, mul_one,
      real_inner_smul_left, real_inner_smul_right, hOrth, mul_zero, add_zero, sq_abs,
      neg_sq, one_pow] using Real.sin_sq_add_cos_sq t
  let L := fderiv ℝ H (γ t)
  have hBound (a : Spatial) (ha : ‖a‖ = 1) : (L a)^2 ≤ ‖L‖^2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg L)]
    simpa only [Real.norm_eq_abs, ha, mul_one] using L.le_opNorm a
  have hConserved := (hConst t).trans (hConst s).symm
  change (L (γ t))^2 + (L (η t))^2 =
    (fderiv ℝ H (γ s) (γ s))^2 + (fderiv ℝ H (γ s) (η s))^2 at hConserved
  rw [← show v = γ s from hs, hEuler v] at hConserved
  rw [show a = γ t from ht]
  apply le_of_sq_le_sq _ (norm_nonneg L)
  dsimp only [c]
  rw [div_pow, sq_abs]
  nlinarith only [hConserved, hBound _ hγ, hBound _ hη, sq_nonneg ‖L‖,
    sq_nonneg (fderiv ℝ H v (η s))]

end Isomerization
