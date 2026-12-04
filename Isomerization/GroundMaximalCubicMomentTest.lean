import Isomerization.GroundMaximalMomentPositiveTests

open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "CubicIndex" => Fin 3 × Fin 3 × Fin 3
local notation "TestIndex" => (Fin 3 ⊕ (Fin 3 × Fin 3)) ⊕ CubicIndex

private def groundMixtureComplexExpectation {a : Type*} [Fintype a]
    (μ : GroundCoefficientMixture a) : Matrix a a ℂ →ₗ[ℂ] ℂ :=
  ∑ j, (μ.weight j : ℂ) • ∑ ab : a × a,
    (conj (μ.coefficient j ab.1) * μ.coefficient j ab.2) • Matrix.entryLinearMap ℂ ℂ ab.1 ab.2

private theorem groundMixtureComplexExpectation_apply {a : Type*} [Fintype a]
    (μ : GroundCoefficientMixture a) (A : Matrix a a ℂ) :
    groundMixtureComplexExpectation μ A =
      ∑ j, (μ.weight j : ℂ) * ∑ ab : a × a,
        conj (μ.coefficient j ab.1) * A ab.1 ab.2 * μ.coefficient j ab.2 := by
  simp only [groundMixtureComplexExpectation, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.entryLinearMap_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Finset.sum_congr rfl
  intro ab _
  ring

private theorem groundMixtureComplexExpectation_eq_real {a l : Type*} [Fintype a]
    (μ : GroundCoefficientMixture a) (A : l → Matrix a a ℂ) (i : l) (hA : (A i).IsHermitian) :
    groundMixtureComplexExpectation μ (A i) =
      ((∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i : ℝ) : ℂ) := by
  rw [groundMixtureComplexExpectation_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.ofReal_mul]
  congr 1
  let z := WithLp.ofLp (μ.coefficient j)
  have hDot : (∑ ab : a × a, conj (μ.coefficient j ab.1) * A i ab.1 ab.2 * μ.coefficient j ab.2) =
      star z ⬝ᵥ A i *ᵥ z := by
    simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rfl
  rw [hDot]
  apply Complex.ext
  · exact (Complex.ofReal_re _).symm
  · rw [Complex.ofReal_im]
    exact hA.im_star_dotProduct_mulVec_self z

open private ground_chargeObservableMatrix_isHermitian from Isomerization.GroundCapAxialMoments in
/-- The physical unrotated cubic Cartesian components are Hermitian. -/
theorem bodyFrameSTFCubicGroundMatrix_isHermitian {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i j l : Fin 3) :
    (bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l).IsHermitian :=
  ground_chargeObservableMatrix_isHermitian m ν side Z U (symmetricTraceFreeCubicChargeKernel i j l) u

/-- The actual moment matrices of ranks one, two and three in the body frame. -/
def bodyFrameDipoleQuadrupoleCubicGroundCoordinates
    {k : ℕ} {a : Type*} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k) :
    TestIndex → Matrix a a ℂ :=
  Sum.elim (bodyFrameDipoleQuadrupoleGroundCoordinates m ν side Z u)
    (fun l => bodyFrameSTFCubicGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u l.1 l.2.1 l.2.2)

section

variable
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))

local notation "Axial" => fun μ : GroundCoefficientMixture a => GroundCoefficientMixture.axialMoment μ m ν side Z u
local notation "Cubic" => fun l : CubicIndex =>
  bodyFrameSTFCubicGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u
    (Prod.fst l) (Prod.fst (Prod.snd l)) (Prod.snd (Prod.snd l))
local notation "Coordinates" => bodyFrameDipoleQuadrupoleCubicGroundCoordinates m ν side Z u

include hk hN hu in
/-- The cubic mixed Cartesian means contract to the literal physical
third axial moment on the complex null cone. -/
theorem GroundCoefficientMixture.axialMoment_three_eq_cubic_expectations
    (μ : GroundCoefficientMixture a) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    Axial μ e 3 = ∑ i, ∑ j, ∑ l, (e i * e j * e l) *
      ((∑ h, μ.weight h * compressedMomentExpectation Cubic (μ.coefficient h) (i, j, l) : ℝ) : ℂ) := by
  let A := bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) e 3 u
  have hExp : Axial μ e 3 = groundMixtureComplexExpectation μ A :=
    (groundMixtureComplexExpectation_apply μ A).symm
  have hA : A = ∑ i, ∑ j, ∑ l, (e i * e j * e l) • Cubic (i, j, l) :=
    bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν side Z _ hk hN.le u hu e he
  rw [hExp, hA]
  have hEval (i j l : Fin 3) :=
    groundMixtureComplexExpectation_eq_real μ Cubic (i, j, l)
      (bodyFrameSTFCubicGroundMatrix_isHermitian m ν side Z _ u i j l)
  simp only [map_sum, map_smul, smul_eq_mul, hEval]

open private zero_axialMonopole zero_axialDipole_of_coordinate_expectations
  zero_axialQuadrupole_of_coordinate_expectations from Isomerization.GroundMaximalMomentPositiveTests in
include hk hN hu in
set_option maxHeartbeats 6500000 in
/-- Maximal third axial order supplies one positive definite test of the
joint physical dipole, quadrupole and cubic moment matrices. -/
theorem exists_posDef_dipole_quadrupole_cubic_test_of_maximal_axial_order_three
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 3, Axial μ e j = 0) →
      ∃ e ∈ complexNullCone, Axial μ e 3 ≠ 0) :
    ∃ c : TestIndex → ℝ, (∑ i, c i • Coordinates i).PosDef := by
  let A := Coordinates
  have hA (i : TestIndex) : (A i).IsHermitian := by
    rcases i with (j | l) | ⟨i, j, l⟩
    · exact bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν side Z _ u j
    · exact compressedFragmentQuadrupoleTest_isHermitian (bodyFrameChargeQuadrupole m ν side Z)
        (Matrix.entryLinearMap ℝ ℝ l.1 l.2) u
    · exact bodyFrameSTFCubicGroundMatrix_isHermitian m ν side Z _ u i j l
  apply exists_posDef_sum_of_no_zero_mixedMomentExpectation A hA
  rintro ⟨ρ, hρ, hTrace, hZero⟩
  obtain ⟨μ, hμ⟩ := exists_groundCoefficientMixture_of_densityMatrix A ρ hρ hTrace
  have hAt (i : TestIndex) : (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i) = 0 :=
    (hμ i).trans (congrFun hZero i)
  have hD (i : Fin 3) : (∑ j, μ.weight j * compressedMomentExpectation
      (bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u)
      (μ.coefficient j) i) = 0 := hAt (.inl (.inl i))
  have hQ (i : Fin 3 × Fin 3) : (∑ j, μ.weight j * compressedMomentExpectation
      (compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν side Z) u)
      (μ.coefficient j) i) = 0 := hAt (.inl (.inr i))
  have hC (i : CubicIndex) : (∑ j, μ.weight j * compressedMomentExpectation Cubic (μ.coefficient j) i) = 0 :=
    hAt (.inr i)
  obtain ⟨e, he, he₀⟩ := hMax μ fun e he j hj => by
    interval_cases j
    · exact zero_axialMonopole m ν side Z u hN μ e
    · exact zero_axialDipole_of_coordinate_expectations m ν side Z u hk hN hu μ hD e
    · exact zero_axialQuadrupole_of_coordinate_expectations m ν side Z u hk hN hu μ hQ e he
  apply he₀
  rw [GroundCoefficientMixture.axialMoment_three_eq_cubic_expectations m ν side Z u hk hN hu μ e he]
  simp only [hC, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]

end
end Isomerization
