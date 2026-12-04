import Isomerization.GroundQuarticOctupoleDipoleExtraction
import Isomerization.GroundCubicRestrictedPositiveTest
import Isomerization.GroundMixedProductReferenceSeparation

open MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

noncomputable section
namespace Isomerization

local notation "CubicIndex" => Fin 3 × Fin 3 × Fin 3

open private spatial_inner_eq_sum from Isomerization.GroundMixedAxialRotation in
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 12000 in
/-- In the physical equal-(3,1) case, maximal mixed moment orders and
the two exact entrance compression laws rule out negative proportionality
of the actual full angular functions. -/
theorem mixedProductGroundQuartic_not_negativeProportional_of_maximal_octupoleDipole
    {n : ℕ} {a b a' : Type*} [Fintype a] [Fintype b] [Fintype a'] [DecidableEq a]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (u' : a' → sobolevGraphClosure S.card) (W : Matrix a' a ℂ)
    (ψ : a × b → ℂ) (hψ : ψ ≠ 0) (μ : GroundCoefficientMixture a') (ω : GroundCoefficientMixture b)
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hW : Wᴴ * W = 1) (hFamily : ∀ i, u i = ∑ j, W j i • u' j)
    (hDipole : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u' i * W = 0)
    (hQuadrupole : ∀ l, Wᴴ * compressedFragmentQuadrupoleCoordinates
      (bodyFrameChargeQuadrupole m ν false Z₁) u' l * W = 0)
    (hMax₃ : ∀ μ : GroundCoefficientMixture a',
      (∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false Z₁ u' e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u' e 3 ≠ 0)
    (hMax₁ : ∀ ω : GroundCoefficientMixture b,
      (∀ e ∈ complexNullCone, ∀ d < 1, ω.axialMoment m ν true Z₂ v e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν true Z₂ v e 1 ≠ 0)
    (hLowRef : ∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false Z₁ u' e d = 0) :
    let H (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ axis₀.val 4).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v
      (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i) μ.weight ω.weight 4 axis₀
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p, H p = -c * P p := by
  intro H P
  rintro ⟨c, hc, hProp⟩
  let C (t : CubicIndex) := bodyFrameSTFCubicGroundMatrix m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u
    t.1 t.2.1 t.2.2
  let C' (t : CubicIndex) := bodyFrameSTFCubicGroundMatrix m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u'
    t.1 t.2.1 t.2.2
  let D := bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v
  let T (t : CubicIndex) := ∑ j, μ.weight j * compressedMomentExpectation C' (μ.coefficient j) t
  let dMean (i : Fin 3) := ∑ j, ω.weight j * compressedMomentExpectation D (ω.coefficient j) i
  have hLower (U : SpatialSO3) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (d : ℕ) (hd : d < 3) :=
    bodyFrameComplexAxialGroundMatrix_below_three_eq_zero_of_lower_compressions m ν false Z₁ u' u W h₁ hN₁
      hu' hu hFamily hDipole hQuadrupole U.toIsometry e he d hd
  have hEq (t : CubicIndex) (l : Fin 3) :
      jointCompressedMomentExpectation ψ (C t) (D l) = (-c : ℂ) * ((T t : ℂ) * (dMean l : ℂ)) := by
    rw [← Complex.ofReal_neg]
    exact bodyFrameQuartic_octupoleDipole_coordinates_eq_of_angular_proportional
      m ν Z₁ Z₂ S u v u' ψ μ ω axis₀ (-c) h₁ h₂ hN₁ hN₂ hu hv hu' hLower hLowRef hProp t l
  obtain ⟨c₃, hCub, hCubMean⟩ := exists_common_cubic_test_of_maximal_axial_order_three
    m ν false Z₁ u' u W h₁ hN₁ hu' hu hW hFamily hDipole hQuadrupole hMax₃ μ hLowRef
  obtain ⟨d, hd⟩ := exists_posDef_dipole_pencil_of_maximal_axial_order_one m ν true Z₂ v h₂ hN₂ hv hMax₁
  let CTest : Matrix a a ℂ := ∑ t, c₃ t • C t
  let DTest : Matrix b b ℂ := ∑ l, d l • D l
  have hTestD : DTest.PosDef := by
    change (∑ i, d i • bodyFrameDipoleCartesianGroundMatrix m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v i).PosDef
    rw [← bodyFrameDipoleGroundPencil_real_eq_sum m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v d]
    exact hd
  have hLeftMean : 0 < ∑ t, c₃ t * T t := hCubMean
  have hRightMean : 0 < ∑ l, d l * dMean l := by
    let Dmix := ∫ x, (∑ j, ω.weight j * fragmentCoefficientDensity v (fun i => ω.coefficient j i) x) •
      bodyFrameChargeDipole m ν true Z₂ x
    have hDmix (i : Fin 3) : Dmix i = dMean i :=
      ω.dipoleCoordinate_eq_expectation m ν true Z₂ v h₂ hN₂.le hv i
    have hNonzero (j : Fin ω.size) : (fun i => ω.coefficient j i) ≠ 0 := by
      intro h
      have h₀ : ω.coefficient j = 0 := (WithLp.equiv 2 _).injective h
      exact zero_ne_one (by simpa only [h₀, norm_zero] using ω.norm_coefficient j)
    have h := bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef m ν true Z₂ v h₂ hN₂.le hv
      (fun j i => ω.coefficient j i) hNonzero ω.weight ω.weight_nonneg ω.sum_weight (WithLp.toLp 2 d) hd
    change 0 < ⟪WithLp.toLp 2 d, Dmix⟫_ℝ at h
    simpa only [spatial_inner_eq_sum, PiLp.toLp_apply, hDmix] using h
  have hPositive := jointCompressedMomentExpectation_re_pos ψ hψ CTest DTest hCub hTestD
  have hSum :
      jointCompressedMomentExpectation ψ CTest DTest =
        (-c : ℂ) * (((∑ t, c₃ t * T t : ℝ) : ℂ) * ((∑ l, d l * dMean l : ℝ) : ℂ)) := by
    change jointCompressedMomentExpectation ψ (∑ t, (c₃ t : ℂ) • C t)
      (∑ l, (d l : ℂ) • D l) = _
    rw [jointCompressedMomentExpectation_sum_smul]
    simp only [hEq, Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset CubicIndex))]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hSum, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] at hPositive
  exact (not_lt_of_ge (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hLeftMean hRightMean)).le) hPositive

end Isomerization
