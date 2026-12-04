import Isomerization.ExteriorBufferedTrialTrace

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

variable {H : Type*} [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℝ H]

/-- Exterior field of a degree-two interior source, obtained by multiplying
the source by the radial factor `r⁻⁵`. -/
def exteriorQuadraticDispersionField (Q : Spatial → H) (x : Spatial) : H :=
  ‖x‖ ^ (-5 : ℤ) • Q x

/-- Multiplying the interior source by the radial factor preserves `C²`
regularity away from the origin. -/
theorem contDiffOn_exteriorQuadraticDispersionField (Q : Spatial → H)
    (hQ : ContDiffOn ℝ 2 Q {x | x ≠ 0}) :
    ContDiffOn ℝ 2 (exteriorQuadraticDispersionField Q) {x | x ≠ 0} := by
  have hR : ContDiffOn ℝ 2 (fun x : Spatial => ‖x‖ ^ (-5 : ℤ)) {x | x ≠ 0} := by
    intro x hx
    have hx₀ : x ≠ 0 := hx
    have h : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ((-5 : ℤ) : ℝ)) x :=
      (contDiffAt_norm ℝ hx₀).rpow_const_of_ne (norm_ne_zero_iff.mpr hx₀)
    simpa only [Real.rpow_intCast] using h.contDiffWithinAt
  exact hR.smul hQ

theorem exteriorQuadraticDispersionField_smul (Q : Spatial → H)
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    (x : Spatial) {t : ℝ} (ht : 0 < t) :
    exteriorQuadraticDispersionField Q (t • x) = t ^ (-3 : ℤ) • exteriorQuadraticDispersionField Q x := by
  simp only [exteriorQuadraticDispersionField, hHom x t ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    mul_zpow, smul_smul, ← zpow_natCast]
  rw [mul_right_comm, ← zpow_add₀ ht.ne']
  rfl

private theorem euler_fderiv_smul_of_zpow_homogeneous {f : Spatial → H} {k : ℤ} {x : Spatial}
    (hf : DifferentiableAt ℝ f x) (hHom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ k • f x) :
    fderiv ℝ f x x = (k : ℝ) • f x := by
  have hRay : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h₁ := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hf.hasFDerivAt hRay (one_smul ℝ x).symm
  have h₂ : HasDerivAt (fun t : ℝ => t ^ k • f x) ((k : ℝ) • f x) 1 := by
    simpa only [one_zpow, mul_one] using
      (hasDerivAt_zpow k (1 : ℝ) (Or.inl one_ne_zero)).smul_const (f x)
  have hPos : ∀ᶠ t : ℝ in 𝓝 1, 0 < t := Ioi_mem_nhds zero_lt_one
  have hNear : (fun t : ℝ => t ^ k • f x) =ᶠ[𝓝 1] (f ∘ fun t : ℝ => t • x) :=
    hPos.mono fun t ht => (hHom t ht).symm
  exact (h₁.congr_of_eventuallyEq hNear).unique h₂

/-- The exterior source obeys the degree `-3` radial Euler equation. -/
theorem exteriorQuadraticDispersionField_euler (Q : Spatial → H)
    (hQ : ContDiffOn ℝ 2 Q {x | x ≠ 0})
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    {x : Spatial} (hx : x ≠ 0) :
    fderiv ℝ (exteriorQuadraticDispersionField Q) x x = (-3 : ℝ) • exteriorQuadraticDispersionField Q x := by
  have hZ := (contDiffOn_exteriorQuadraticDispersionField Q hQ).contDiffAt (isOpen_ne.mem_nhds hx)
  have h := euler_fderiv_smul_of_zpow_homogeneous (k := -3) (hZ.differentiableAt (by norm_num))
    (fun t ht => exteriorQuadraticDispersionField_smul Q hHom x ht)
  exact_mod_cast h

/-- The squared field on the unit direction is the normalized dispersion
coefficient at every point on its exterior ray. -/
theorem exteriorQuadraticDispersionField_scaled_norm_sq (Q : Spatial → H)
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    {x : Spatial} (hx : x ≠ 0) :
    ‖x‖ ^ (6 : ℕ) * ‖exteriorQuadraticDispersionField Q x‖ ^ 2 =
      ‖exteriorQuadraticDispersionField Q (‖x‖⁻¹ • x)‖ ^ 2 := by
  let r := ‖x‖
  let y := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hy : r • y = x := smul_inv_smul₀ hr.ne' x
  have hQ : exteriorQuadraticDispersionField Q x = r ^ (-3 : ℤ) • exteriorQuadraticDispersionField Q y :=
    (congrArg (exteriorQuadraticDispersionField Q) hy.symm).trans
      (exteriorQuadraticDispersionField_smul Q hHom y hr)
  change r ^ (6 : ℕ) * ‖exteriorQuadraticDispersionField Q x‖ ^ 2 = _
  have hR : r ^ (6 : ℕ) * (r ^ (-3 : ℤ)) ^ (2 : ℕ) = 1 := by
    rw [zpow_neg]
    change r ^ (6 : ℕ) * ((r ^ (3 : ℕ))⁻¹) ^ (2 : ℕ) = 1
    field_simp [hr.ne']
  rw [hQ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zpow_nonneg hr.le _), mul_pow, ← mul_assoc, hR, one_mul]

private theorem fderiv_fderiv_linear_comp_apply (L : H →L[ℝ] ℝ) {F : Spatial → H} {x : Spatial}
    (hF : ContDiffAt ℝ 2 F x) (u v : Spatial) :
    fderiv ℝ (fderiv ℝ (L ∘ F)) x u v = L (fderiv ℝ (fderiv ℝ F) x u v) := by
  let T := (ContinuousLinearMap.compL ℝ Spatial H ℝ) L
  have hNear : fderiv ℝ (L ∘ F) =ᶠ[𝓝 x] (T ∘ fderiv ℝ F) :=
    (hF.eventually (by simp)).mono fun y hy =>
      (L.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hD := (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  rw [hNear.fderiv_eq, (T.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  rfl

end Normed

/-- A harmonic interior quadratic source has a harmonic exterior field. -/
theorem exteriorQuadraticDispersionField_harmonic [InnerProductSpace ℝ H]
    (Q : Spatial → H) (hQ : ContDiffOn ℝ 2 Q {x | x ≠ 0})
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    {x : Spatial} (hx : x ≠ 0)
    (hH : ∑ i, fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0) :
    ∑ i, fderiv ℝ (fderiv ℝ (exteriorQuadraticDispersionField Q)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let Z := exteriorQuadraticDispersionField Q
  let W := ∑ i, fderiv ℝ (fderiv ℝ Z) x (b i) (b i)
  let L := innerSL ℝ W
  have hQAt := hQ.contDiffAt (isOpen_ne.mem_nhds hx)
  have hZAt : ContDiffAt ℝ 2 Z x :=
    (contDiffOn_exteriorQuadraticDispersionField Q hQ).contDiffAt (isOpen_ne.mem_nhds hx)
  have hP : ContDiffAt ℝ 2 (L ∘ Q) x := L.contDiff.contDiffAt.comp x hQAt
  have hPHom (y : Spatial) (t : ℝ) (ht : 0 < t) : (L ∘ Q) (t • y) = t ^ (2 : ℕ) * (L ∘ Q) y := by
    simp only [Function.comp_apply, hHom y t ht, map_smul, smul_eq_mul]
  have hPTrace : (spatialHessianMatrix (L ∘ Q) x).trace = 0 := by
    have h : ∑ i, fderiv ℝ (fderiv ℝ Q) x (b i) (b i) = 0 := hH
    change (∑ i, fderiv ℝ (fderiv ℝ (L ∘ Q)) x (b i) (b i)) = 0
    simp only [fderiv_fderiv_linear_comp_apply L hQAt, ← map_sum, h, map_zero]
  have hExterior : exteriorHomogeneousPotential 2 (L ∘ Q) = L ∘ Z := by
    funext y
    change ‖y‖ ^ (-5 : ℤ) * L (Q y) = L (‖y‖ ^ (-5 : ℤ) • Q y)
    rw [map_smul, smul_eq_mul]
  have hExt := trace_spatialHessianMatrix_exteriorHomogeneousPotential_of_ne_zero 2 hx hPHom hP hPTrace
  rw [hExterior] at hExt
  change (∑ i, fderiv ℝ (fderiv ℝ (L ∘ Z)) x (b i) (b i)) = 0 at hExt
  have hVector (i : Fin 3) : fderiv ℝ (fderiv ℝ (L ∘ Z)) x (b i) (b i) =
      L (fderiv ℝ (fderiv ℝ Z) x (b i) (b i)) := fderiv_fderiv_linear_comp_apply L hZAt (b i) (b i)
  simp only [hVector, ← map_sum] at hExt
  change ⟪W, W⟫_ℝ = 0 at hExt
  rw [real_inner_self_eq_norm_sq] at hExt
  exact norm_eq_zero.mp (pow_eq_zero hExt)

/-- A degree-two harmonic source satisfies the trace lower bound for the
square of its exterior dispersion field. -/
theorem trace_spatialHessianMatrix_exteriorQuadraticDispersionField_ge [InnerProductSpace ℝ H]
    (Q : Spatial → H) (hQ : ContDiffOn ℝ 2 Q {x | x ≠ 0})
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    {x : Spatial} (hx : x ≠ 0)
    (hH : ∑ i, fderiv ℝ (fderiv ℝ Q) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0) :
    18 * ‖exteriorQuadraticDispersionField Q x‖ ^ 2 / ‖x‖ ^ 2 ≤
      (spatialHessianMatrix (fun y => ‖exteriorQuadraticDispersionField Q y‖ ^ 2) x).trace :=
  trace_spatialHessianMatrix_dispersion_ge (exteriorQuadraticDispersionField Q)
    (contDiffOn_exteriorQuadraticDispersionField Q hQ) hx
    (exteriorQuadraticDispersionField_harmonic Q hQ hHom hx hH)
    (exteriorQuadraticDispersionField_euler Q hQ hHom hx)

end Isomerization
