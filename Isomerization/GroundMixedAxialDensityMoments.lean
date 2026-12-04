import Isomerization.GroundMixedAxialMeanMoments
import Isomerization.GroundMixedOctupoleQuadrupoleMoments
import Isomerization.CapNullConeMomentFaithfulness

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

private def complexAxialDipoleMap (e : Fin 3 → ℂ) : Spatial →L[ℝ] ℂ :=
  ∑ i, e i • Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private theorem complexAxialDipoleMap_apply (e : Fin 3 → ℂ) (x : Spatial) :
    complexAxialDipoleMap e x = complexCoulombAxial e x := by
  simp only [complexAxialDipoleMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, complexCoulombAxial, smul_eq_mul]
  rfl

/-- The first unrotated axial mixed moment is the linear contraction of
the physical dipole mean. -/
theorem bodyFrameComplexAxialMixedMoment_one_eq_dipole
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : ι → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z k (u i))
    (α : a → ℝ) (z : a → ι → ℂ) (e : Fin 3 → ℂ) :
    let f (x : Positions k) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
    bodyFrameComplexAxialMixedMoment m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 =
      complexCoulombAxial e (∫ x, f x • bodyFrameChargeDipole m ν b Z x) := by
  intro f
  let D := bodyFrameChargeDipole m ν b Z (k := k)
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν b Z k
  have hI : Integrable (fun x => f x • D x) :=
    integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu z α _ hCont hC 1 hGrowth
  rw [bodyFrameComplexAxialMixedMoment_eq_density_integral m ν b Z _ hk hNe u hu α z e 1,
    ← complexAxialDipoleMap_apply, ← (complexAxialDipoleMap e).integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.real_smul, map_smul]
  apply congrArg (f x • ·)
  simp only [D, bodyFrameChargeDipole, chargeDipole, map_sum, map_smul, complexAxialDipoleMap_apply,
    bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, LinearIsometryEquiv.coe_refl, id_eq,
    pow_one, Complex.real_smul]

/-- Vanishing first axial moment on the null cone forces the actual
unrotated mixed dipole to vanish. -/
theorem mixedBodyFrameChargeDipole_eq_zero_of_axial
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : ι → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z k (u i))
    (α : a → ℝ) (z : a → ι → ℂ)
    (h : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0) :
    (∫ x, (∑ h, α h * fragmentCoefficientDensity u (z h) x) • bodyFrameChargeDipole m ν b Z x) = 0 := by
  let D := ∫ x, (∑ h, α h * fragmentCoefficientDensity u (z h) x) • bodyFrameChargeDipole m ν b Z x
  have hZero (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) : ∑ i, e i * (D i : ℂ) = 0 := by
    rw [← show complexCoulombAxial e D = ∑ i, e i * (D i : ℂ) from rfl,
      ← bodyFrameComplexAxialMixedMoment_one_eq_dipole m ν b Z hk hNe u hu α z e]
    exact h e he
  apply PiLp.ext
  intro i
  change D i = (0 : ℝ)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  exact linearMoment_coeff_eq_zero_of_complexNullCone (fun j => (D j : ℂ)) hZero i

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def complexAxialQuadrupoleMap (e : Fin 3 → ℂ) : M →L[ℝ] ℂ :=
  ∑ i, ∑ j, (e i * e j) • Complex.ofRealCLM.comp
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private theorem complexAxialQuadrupoleMap_apply (e : Fin 3 → ℂ) (Q : M) :
    complexAxialQuadrupoleMap e Q = ∑ i, ∑ j, (e i * e j) * (Q i j : ℂ) := by
  simp only [complexAxialQuadrupoleMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  rfl

private theorem complexAxialQuadrupoleMap_one (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    complexAxialQuadrupoleMap e 1 = 0 := by
  rw [complexAxialQuadrupoleMap_apply]
  change ∑ i, e i ^ 2 = 0 at he
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hji
    simp [Matrix.one_apply_ne hji.symm]
  · simp

private theorem complexAxialQuadrupoleMap_outer (e : Fin 3 → ℂ) (x : Spatial) :
    complexAxialQuadrupoleMap e (spatialOuter x x) = complexCoulombAxial e x ^ 2 := by
  rw [complexAxialQuadrupoleMap_apply, complexCoulombAxial, pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (e i * e j) * (↑(x i * x j) : ℂ) = _
  push_cast
  ring

/-- A second axial mixed moment on the null cone is the complex
quadratic contraction of the physical traceless quadrupole mean. -/
theorem bodyFrameComplexAxialMixedMoment_two_eq_quadrupole
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : ι → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z k (u i))
    (α : a → ℝ) (z : a → ι → ℂ) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let f (x : Positions k) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
    let Q := ∫ x, f x • bodyFrameChargeQuadrupole m ν b Z x
    bodyFrameComplexAxialMixedMoment m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 =
      ∑ i, ∑ j, (e i * e j) * (Q i j : ℂ) := by
  intro f Q
  let Q₀ := bodyFrameChargeQuadrupole m ν b Z (k := k)
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν b Z k
  have hI : Integrable (fun x => f x • Q₀ x) :=
    integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu z α _ hCont hC 2 hGrowth
  rw [bodyFrameComplexAxialMixedMoment_eq_density_integral m ν b Z _ hk hNe u hu α z e 2,
    ← complexAxialQuadrupoleMap_apply, show Q = ∫ x, f x • Q₀ x from rfl,
    ← (complexAxialQuadrupoleMap e).integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.real_smul, map_smul]
  apply congrArg (f x • ·)
  simp only [Q₀, bodyFrameChargeQuadrupole, chargeQuadrupoleTensor, map_sub, map_sum, map_smul,
    complexAxialQuadrupoleMap_one e he, smul_zero, sub_zero, complexAxialQuadrupoleMap_outer,
    bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, LinearIsometryEquiv.coe_refl, id_eq,
    Complex.real_smul]

/-- Vanishing second axial moment on the null cone forces the physical
mixed quadrupole to vanish. -/
theorem mixedBodyFrameChargeQuadrupole_eq_zero_of_axial
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : ι → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z k (u i))
    (α : a → ℝ) (z : a → ι → ℂ)
    (h : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 = 0) :
    (∫ x, (∑ h, α h * fragmentCoefficientDensity u (z h) x) • bodyFrameChargeQuadrupole m ν b Z x) = 0 := by
  let Q := ∫ x, (∑ h, α h * fragmentCoefficientDensity u (z h) x) • bodyFrameChargeQuadrupole m ν b Z x
  have hQ := mixedBodyFrameChargeQuadrupole_transpose_trace m ν b Z hk hNe u hu z α
  have hS (i j : Fin 3) : (Q i j : ℂ) = (Q j i : ℂ) :=
    congrArg (fun T : M => (T j i : ℂ)) hQ.1
  have hT : ∑ i, (Q i i : ℂ) = 0 := by exact_mod_cast hQ.2
  have hZero (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      ∑ i, ∑ j, (e i * e j) * (Q i j : ℂ) = 0 :=
    (bodyFrameComplexAxialMixedMoment_two_eq_quadrupole m ν b Z hk hNe u hu α z e he).symm.trans (h e he)
  ext i j
  exact_mod_cast quadraticMoment_coeff_eq_zero_of_complexNullCone (fun i j => (Q i j : ℂ)) hS hT hZero i j

end Isomerization
