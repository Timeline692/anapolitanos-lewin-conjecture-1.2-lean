import Isomerization.GroundMixedOctupoleQuadrupoleContinuity
import Isomerization.GroundMixedAxialDensityMoments
import Isomerization.GroundMixedQuinticReferenceSlice

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxHeartbeats 10000000 in
/-- Unrotated leading axial witnesses of degrees three and two identify
a continuous physical quintic with a path-connected negative set. -/
theorem mixedProductGroundQuintic_octupoleQuadrupole_of_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j)) :
    let I := LinearIsometryEquiv.refl ℝ Spatial
    let L := bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z
    let R := bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w
    (∀ e ∈ complexNullCone, ∀ d < (3 : ℕ), L e d = 0) →
    (∀ e ∈ complexNullCone, ∀ d < (2 : ℕ), R e d = 0) →
    (∃ e ∈ complexNullCone, L e 3 ≠ 0) →
    (∃ e ∈ complexNullCone, R e 2 ≠ 0) →
    let F := mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β axis₀
    Continuous F ∧ IsPathConnected {p | F p < 0} := by
  intro I L R hLowL hLowR hL hR F
  have hD₁ := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν false Z₁ h₁ hN₁.le u hu α z
    (fun e he => hLowL e he 1 (by decide))
  have hD₂ := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν true Z₂ h₂ hN₂.le v hv β w
    (fun e he => hLowR e he 1 (by decide))
  have hQ₁ := mixedBodyFrameChargeQuadrupole_eq_zero_of_axial m ν false Z₁ h₁ hN₁.le u hu α z
    (fun e he => hLowL e he 2 (by decide))
  obtain ⟨P, hP⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν false Z₁ I h₁ hN₁.le u hu α z 3
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν true Z₂ I h₂ hN₂.le v hv β w 2
  have hPn : ∃ e ∈ complexNullCone, P.eval e ≠ 0 := by simpa only [hP] using hL
  have hQn : ∃ e ∈ complexNullCone, Q.eval e ≠ 0 := by simpa only [hQ] using hR
  obtain ⟨e, he, hBoth⟩ := exists_complexNullCone_eval_mul_ne_zero hPn hQn
  rw [map_mul, hP, hQ, mul_ne_zero_iff] at hBoth
  have hQuintic := bodyFrameMixedGroundCoulombPolynomial_fifth_ne_zero_of_axial m ν Z₁ Z₂ S I I
    u v α β z w h₁ h₂ hN₁.le hN₂.le hu hv e he (p := 3) (q := 2) (by decide)
    (hLowL e he) (hLowR e he) hBoth.1 hBoth.2
  obtain ⟨E, hE⟩ := exists_unit_bodyFrameMixedGroundCoulombFifth_ne_zero_of_polynomial
    m ν Z₁ Z₂ S I I u v α β z w hQuintic
  have hF : mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β E (1, 1) ≠ 0 := by
    rw [mixedProductBodyFrameQuintic_eq_fifth m ν Z₁ Z₂ S u v z w α β h₁ h₂ hN₁.le hN₂.le hu hv,
      toIsometry_one]
    exact hE
  have hEq := mixedProductGroundQuintic_eq_octupoleQuadrupole_source m ν Z₁ Z₂ S u v z w α β E
    h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ hQ₁ 1 1
  let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
  let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) x
  let C := mixedSpatialSymmetricCubic volume f (fun x =>
    chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x))
  let Q₂ := ∫ x, g x • bodyFrameChargeQuadrupole m ν true Z₂ x
  change _ = Matrix.trace (((1 / 2 : ℝ) • spatialHessianMatrix
    (exteriorHomogeneousPotential 3 C.polynomial) (axis E (1 : SpatialSO3)⁻¹).val) *
    rotateQuadrupole ((1 : SpatialSO3)⁻¹ * 1) Q₂) at hEq
  rw [hEq] at hF
  have hQ₂ : Q₂ ≠ 0 := by
    intro hzero
    exact hF (by simp [hzero])
  have hC : C.Nonzero := by
    by_contra h
    have hs (i : Fin 3) : C.slice i = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    have hp : C.polynomial = 0 := by
      funext x
      simp [SpatialSymmetricCubic.polynomial, SpatialSymmetricCubic.slicePolynomial, hs, spatialQuadratic]
    have hzero : exteriorHomogeneousPotential 3 C.polynomial = 0 := by
      funext x
      simp [exteriorHomogeneousPotential, hp]
    have hH (x : Spatial) : spatialHessianMatrix (0 : Spatial → ℝ) x = 0 := by
      apply (spatialHessianMatrix_eq_zero_iff _ _).mpr
      change fderiv ℝ (fderiv ℝ (0 : Spatial → ℝ)) x = 0
      simp
    apply hF
    simp [hzero, hH]
  exact ⟨continuous_mixedProductGroundQuintic_octupoleQuadrupole m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ hQ₁,
    isPathConnected_mixedProductGroundQuintic_octupoleQuadrupole m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv hC hQ₂ hD₁ hD₂ hQ₁⟩

end Isomerization
