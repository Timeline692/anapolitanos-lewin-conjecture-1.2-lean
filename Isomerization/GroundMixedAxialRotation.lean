import Isomerization.GroundMixedAxialPolynomial

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

private def directionReal (e : Fin 3 → ℂ) : Spatial := WithLp.toLp 2 (fun i => (e i).re)

private def directionImag (e : Fin 3 → ℂ) : Spatial := WithLp.toLp 2 (fun i => (e i).im)

private def directionOfParts (a b : Spatial) : Fin 3 → ℂ := fun i => (a i : ℂ) + (b i : ℂ) * Complex.I

private theorem directionOfParts_re (a b : Spatial) (i : Fin 3) :
    (directionOfParts a b i).re = a i := by
  simp [directionOfParts, Complex.mul_re]

private theorem directionOfParts_im (a b : Spatial) (i : Fin 3) :
    (directionOfParts a b i).im = b i := by
  simp [directionOfParts, Complex.mul_im]

private theorem directionReal_ofParts (a b : Spatial) : directionReal (directionOfParts a b) = a := by
  apply PiLp.ext
  intro i
  exact directionOfParts_re a b i

private theorem directionImag_ofParts (a b : Spatial) : directionImag (directionOfParts a b) = b := by
  apply PiLp.ext
  intro i
  exact directionOfParts_im a b i

private theorem directionOfParts_real_imag (e : Fin 3 → ℂ) :
    directionOfParts (directionReal e) (directionImag e) = e := by
  funext i
  exact Complex.re_add_im (e i)

private theorem directionReal_add (e f : Fin 3 → ℂ) :
    directionReal (e + f) = directionReal e + directionReal f := by
  apply PiLp.ext
  intro i
  rfl

private theorem directionImag_add (e f : Fin 3 → ℂ) :
    directionImag (e + f) = directionImag e + directionImag f := by
  apply PiLp.ext
  intro i
  rfl

private theorem directionReal_smul (c : ℂ) (e : Fin 3 → ℂ) :
    directionReal (c • e) = c.re • directionReal e - c.im • directionImag e := by
  apply PiLp.ext
  intro i
  rfl

private theorem directionImag_smul (c : ℂ) (e : Fin 3 → ℂ) :
    directionImag (c • e) = c.re • directionImag e + c.im • directionReal e := by
  apply PiLp.ext
  intro i
  change c.re * (e i).im + c.im * (e i).re = _
  rfl

/-- The complex-linear extension of the transpose of a real spatial isometry.
The transpose acts on the direction paired with a rotated position. -/
def complexSpatialDualRotation (U : Spatial ≃ₗᵢ[ℝ] Spatial) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun e := directionOfParts (U.symm (directionReal e)) (U.symm (directionImag e))
  invFun e := directionOfParts (U (directionReal e)) (U (directionImag e))
  left_inv e := by
    simp only [directionReal_ofParts, directionImag_ofParts, U.apply_symm_apply,
      directionOfParts_real_imag]
  right_inv e := by
    simp only [directionReal_ofParts, directionImag_ofParts, U.symm_apply_apply,
      directionOfParts_real_imag]
  map_add' e f := by
    funext i
    apply Complex.ext <;> simp only [directionOfParts_re, directionOfParts_im, Pi.add_apply,
      Complex.add_re, Complex.add_im, directionReal_add, directionImag_add, map_add, PiLp.add_apply]
  map_smul' c e := by
    funext i
    apply Complex.ext <;> simp only [RingHom.id_apply, directionOfParts_re, directionOfParts_im,
      directionReal_smul, directionImag_smul, map_sub, map_add, map_smul, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]

theorem complexSpatialDualRotation_symm (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    (complexSpatialDualRotation U).symm = complexSpatialDualRotation U.symm := by
  ext e i
  rfl

private theorem directionReal_dual (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) :
    directionReal (complexSpatialDualRotation U e) = U.symm (directionReal e) :=
  directionReal_ofParts _ _

private theorem directionImag_dual (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) :
    directionImag (complexSpatialDualRotation U e) = U.symm (directionImag e) :=
  directionImag_ofParts _ _

private theorem spatial_inner_eq_sum (a b : Spatial) : ⟪a, b⟫_ℝ = ∑ i, a i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem complexCoulombAxial_eq_inner_parts (e : Fin 3 → ℂ) (w : Spatial) :
    complexCoulombAxial e w =
      (⟪directionReal e, w⟫_ℝ : ℂ) + (⟪directionImag e, w⟫_ℝ : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [complexCoulombAxial, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, spatial_inner_eq_sum, directionReal, directionImag]

/-- Pairing a complex direction with a rotated real position is pairing its
dual rotation with the original position. -/
theorem complexCoulombAxial_dualRotation (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (w : Spatial) :
    complexCoulombAxial (complexSpatialDualRotation U e) w = complexCoulombAxial e (U w) := by
  simp only [complexCoulombAxial_eq_inner_parts, directionReal_dual, directionImag_dual]
  have h (a : Spatial) : ⟪U.symm a, w⟫_ℝ = ⟪a, U w⟫_ℝ := by
    rw [← U.inner_map_map (U.symm a) w, U.apply_symm_apply]
  rw [h, h]

private theorem complexDirection_square_sum_eq_inner_parts (e : Fin 3 → ℂ) :
    (∑ i, e i ^ 2) =
      ((⟪directionReal e, directionReal e⟫_ℝ - ⟪directionImag e, directionImag e⟫_ℝ : ℝ) : ℂ) +
        ((2 * ⟪directionReal e, directionImag e⟫_ℝ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [pow_two, Complex.re_sum, Complex.mul_re, spatial_inner_eq_sum,
      directionReal, directionImag, Finset.sum_sub_distrib]
  · simp only [pow_two, Complex.im_sum, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add,
      spatial_inner_eq_sum, directionReal, directionImag, PiLp.toLp_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem complexSpatialDualRotation_mem_complexNullCone_iff
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) :
    complexSpatialDualRotation U e ∈ complexNullCone ↔ e ∈ complexNullCone := by
  change (∑ i, complexSpatialDualRotation U e i ^ 2) = 0 ↔ (∑ i, e i ^ 2) = 0
  simp only [complexDirection_square_sum_eq_inner_parts, directionReal_dual, directionImag_dual,
    U.symm.inner_map_map]

private theorem bodyFrameComplexAxialChargeMoment_rotation (m : Molecule)
    (ν : Fin m.nuclei → Bool) (side : Bool) (Z : Configuration (nuclearFragment m ν side))
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (d : ℕ) {k : ℕ} (p : Positions k) :
    bodyFrameComplexAxialChargeMoment m ν side Z U e d p =
      bodyFrameComplexAxialChargeMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
        (complexSpatialDualRotation U e) d p := by
  simp only [bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment,
    LinearIsometryEquiv.coe_refl, id_eq, complexCoulombAxial_dualRotation]

/-- The physical mixed axial moment in a rotated fragment equals the body
frame moment evaluated at the dual-rotated complex direction. -/
theorem bodyFrameComplexAxialMixedMoment_rotation
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure n) (w : κ → ℝ) (z : κ → ι → ℂ)
    (e : Fin 3 → ℂ) (d : ℕ) :
    bodyFrameComplexAxialMixedMoment m ν side Z U u w z e d =
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u w z
        (complexSpatialDualRotation U e) d := by
  have hMatrix : bodyFrameComplexAxialGroundMatrix m ν side Z U e d u =
      bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
        (complexSpatialDualRotation U e) d u := by
    funext i j
    unfold bodyFrameComplexAxialGroundMatrix
    apply Finset.sum_congr rfl
    intro s _
    change (∫ p, (conj ((u i).val (s, none) p) * (u j).val (s, none) p) *
        bodyFrameComplexAxialChargeMoment m ν side Z U e d p) =
      (∫ p, (conj ((u i).val (s, none) p) * (u j).val (s, none) p) *
        bodyFrameComplexAxialChargeMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
          (complexSpatialDualRotation U e) d p)
    simp only [bodyFrameComplexAxialChargeMoment_rotation m ν side Z U]
  simp only [bodyFrameComplexAxialMixedMoment, hMatrix]

section RotationInvariants

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
  (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure n) (w : κ → ℝ) (z : κ → ι → ℂ) (d : ℕ)

local notation "Moment" => bodyFrameComplexAxialMixedMoment m ν side Z

/-- Vanishing of the physical mixed moment on the complex null cone is
independent of the fragment rotation. -/
theorem bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff :
    (∀ e ∈ complexNullCone, Moment U u w z e d = 0) ↔
      (∀ e ∈ complexNullCone, Moment (LinearIsometryEquiv.refl ℝ Spatial) u w z e d = 0) := by
  constructor
  · intro h e he
    let e' := (complexSpatialDualRotation U).symm e
    have hEq : complexSpatialDualRotation U e' = e := (complexSpatialDualRotation U).apply_symm_apply e
    have he' : e' ∈ complexNullCone :=
      (complexSpatialDualRotation_mem_complexNullCone_iff U e').mp (hEq.symm ▸ he)
    have hm := h e' he'
    rwa [bodyFrameComplexAxialMixedMoment_rotation m ν side Z U u w z, hEq] at hm
  · intro h e he
    rw [bodyFrameComplexAxialMixedMoment_rotation m ν side Z U u w z]
    exact h _ ((complexSpatialDualRotation_mem_complexNullCone_iff U e).mpr he)

/-- Existence of a nonzero complex null-cone moment is independent of the
fragment rotation. -/
theorem bodyFrameComplexAxialMixedMoment_exists_cone_ne_zero_rotation_iff :
    (∃ e ∈ complexNullCone, Moment U u w z e d ≠ 0) ↔
      (∃ e ∈ complexNullCone, Moment (LinearIsometryEquiv.refl ℝ Spatial) u w z e d ≠ 0) := by
  classical
  rw [← not_iff_not]
  push_neg
  exact bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff m ν side Z U u w z d

end RotationInvariants

end Isomerization
