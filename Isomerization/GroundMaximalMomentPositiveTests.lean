import Isomerization.GroundMaximalMomentDensityCoordinates
import Isomerization.GroundCubicKernelCompression
import Isomerization.GroundMixedCubicMeanReference

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

section

variable
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))

local notation "Dipole" => bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u
local notation "Pencil" => bodyFrameDipoleGroundPencil m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u
local notation "ChargeQ" => bodyFrameChargeQuadrupole m ν side Z (k := k)
local notation "Quadrupole" => compressedFragmentQuadrupoleCoordinates ChargeQ u
local notation "Axial" => fun μ : GroundCoefficientMixture a => GroundCoefficientMixture.axialMoment μ m ν side Z u

include hN in
private theorem zero_axialMonopole (μ : GroundCoefficientMixture a) (e : Fin 3 → ℂ) : Axial μ e 0 = 0 :=
  bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν side Z _ u μ.weight (fun j i => μ.coefficient j i) e hN

include hk hN hu in
private theorem zero_axialDipole_of_coordinate_expectations (μ : GroundCoefficientMixture a)
    (hD : ∀ i, (∑ j, μ.weight j * compressedMomentExpectation Dipole (μ.coefficient j) i) = 0)
    (e : Fin 3 → ℂ) : Axial μ e 1 = 0 := by
  let D := ∫ x, (∑ j, μ.weight j * fragmentCoefficientDensity u (fun i => μ.coefficient j i) x) •
    bodyFrameChargeDipole m ν side Z x
  have hZero : D = 0 := by
    apply PiLp.ext
    intro i
    exact (μ.dipoleCoordinate_eq_expectation m ν side Z u hk hN.le hu i).trans (hD i)
  calc
    _ = complexCoulombAxial e D := bodyFrameComplexAxialMixedMoment_one_eq_dipole m ν side Z hk hN.le u hu
      μ.weight (fun j i => μ.coefficient j i) e
    _ = 0 := by simp [hZero, complexCoulombAxial]

include hk hN hu in
private theorem zero_axialQuadrupole_of_coordinate_expectations (μ : GroundCoefficientMixture a)
    (hQ : ∀ l, (∑ j, μ.weight j * compressedMomentExpectation Quadrupole (μ.coefficient j) l) = 0)
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) : Axial μ e 2 = 0 := by
  let Q := ∫ x, (∑ j, μ.weight j * fragmentCoefficientDensity u (fun i => μ.coefficient j i) x) • ChargeQ x
  have hZero : Q = 0 := Matrix.ext fun i j =>
    (μ.quadrupoleCoordinate_eq_expectation m ν side Z u hk hN.le hu (i, j)).trans (hQ (i, j))
  calc
    _ = ∑ i, ∑ j, (e i * e j) * (Q i j : ℂ) :=
      bodyFrameComplexAxialMixedMoment_two_eq_quadrupole m ν side Z hk hN.le u hu
        μ.weight (fun j i => μ.coefficient j i) e he
    _ = 0 := by simp [hZero]

include hk hN hu in
/-- If every mixture whose lower moments vanish has a nonzero first
axial moment, the actual fragment dipole has a positive definite test. -/
theorem exists_posDef_dipole_pencil_of_maximal_axial_order_one
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 1, Axial μ e j = 0) →
      ∃ e ∈ complexNullCone, Axial μ e 1 ≠ 0) :
    ∃ d : Fin 3 → ℝ, (Pencil (fun i => (d i : ℂ))).PosDef := by
  apply exists_posDef_bodyFrameDipoleGroundPencil_of_no_zero_mixedDipole
  rintro ⟨ρ, hρ, hTrace, hZero⟩
  obtain ⟨μ, hμ⟩ := exists_groundCoefficientMixture_of_densityMatrix Dipole ρ hρ hTrace
  have hD (i : Fin 3) : (∑ j, μ.weight j * compressedMomentExpectation Dipole (μ.coefficient j) i) = 0 :=
    (hμ i).trans (congrFun hZero i)
  obtain ⟨e, _, he⟩ := hMax μ fun e _ j hj => by
    obtain rfl : j = 0 := by omega
    exact zero_axialMonopole m ν side Z u hN μ e
  exact he (zero_axialDipole_of_coordinate_expectations m ν side Z u hk hN hu μ hD e)

include hk hN hu in
set_option maxHeartbeats 4200000 in
/-- Maximal second axial order yields a common ambient positive
definite combination of the physical dipole and traceless quadrupole. -/
theorem exists_posDef_dipole_quadrupole_test_of_maximal_axial_order_two
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 2, Axial μ e j = 0) →
      ∃ e ∈ complexNullCone, Axial μ e 2 ≠ 0) :
    ∃ (d : Spatial) (L : M →ₗ[ℝ] ℝ),
      (Pencil (fun i => (d i : ℂ)) + compressedFragmentQuadrupoleTest ChargeQ L u).PosDef := by
  apply exists_posDef_bodyFrameDipoleQuadrupoleTest_of_no_zero_mixedMoments m ν side Z u hk hN.le hu
  rintro ⟨ρ, hρ, hTrace, hZero⟩
  let A := bodyFrameDipoleQuadrupoleGroundCoordinates m ν side Z u
  obtain ⟨μ, hμ⟩ := exists_groundCoefficientMixture_of_densityMatrix A ρ hρ hTrace
  have hAt (l : Fin 3 ⊕ (Fin 3 × Fin 3)) :
      (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) l) = 0 :=
    (hμ l).trans (congrFun hZero l)
  have hD (i : Fin 3) : (∑ j, μ.weight j * compressedMomentExpectation Dipole (μ.coefficient j) i) = 0 :=
    hAt (.inl i)
  have hQ (l : Fin 3 × Fin 3) :
      (∑ j, μ.weight j * compressedMomentExpectation Quadrupole (μ.coefficient j) l) = 0 :=
    hAt (.inr l)
  obtain ⟨e, he, he₀⟩ := hMax μ fun e _ j hj => by
    interval_cases j
    · exact zero_axialMonopole m ν side Z u hN μ e
    · exact zero_axialDipole_of_coordinate_expectations m ν side Z u hk hN hu μ hD e
  exact he₀ (zero_axialQuadrupole_of_coordinate_expectations m ν side Z u hk hN hu μ hQ e he)

include hk hN hu in
set_option maxHeartbeats 5500000 in
/-- The same quadrupole test is strictly positive on the dipole-kernel
entrance family and on the leading mean of the ambient reference.
The reference mixture may be supported anywhere in the ambient family. -/
theorem exists_common_quadrupole_test_of_maximal_axial_order_two
    {b : Type*} [Fintype b] [DecidableEq b]
    (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : Vᴴ * V = 1) (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hKernel : ∀ i, Dipole i * V = 0)
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 2, Axial μ e j = 0) →
      ∃ e ∈ complexNullCone, Axial μ e 2 ≠ 0)
    (μ : GroundCoefficientMixture a) (hLow : ∀ e ∈ complexNullCone, Axial μ e 1 = 0) :
    ∃ L : M →ₗ[ℝ] ℝ,
      (compressedFragmentQuadrupoleTest ChargeQ L v).PosDef ∧
      0 < L (∫ x, (∑ j, μ.weight j * fragmentCoefficientDensity u (fun i => μ.coefficient j i) x) • ChargeQ x) := by
  obtain ⟨d, L, hP⟩ := exists_posDef_dipole_quadrupole_test_of_maximal_axial_order_two
    m ν side Z u hk hN hu hMax
  have hDker : Pencil (fun i => (d i : ℂ)) * V = 0 := by
    rw [bodyFrameDipoleGroundPencil_real_eq_sum]
    simp only [Matrix.sum_mul, Matrix.smul_mul, hKernel, smul_zero, Finset.sum_const_zero]
  have hQ := compressedFragmentQuadrupoleTest_posDef_of_combined_on_dipoleKernel
    m ν side Z u v V hV hFamily hk hN.le hu d L hP hDker
  have hDzero := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν side Z hk hN.le u hu
    μ.weight (fun j i => μ.coefficient j i) hLow
  have hz (j : Fin μ.size) : (fun i => μ.coefficient j i) ≠ 0 := by
    intro he
    have hZero : μ.coefficient j = 0 := (WithLp.equiv 2 _).injective he
    exact zero_ne_one (by simpa only [hZero, norm_zero] using μ.norm_coefficient j)
  exact ⟨L, hQ, bodyFrameMixedMeanQuadrupole_test_pos_of_combined_pencil_posDef
    m ν side Z u hk hN.le hu (fun j i => μ.coefficient j i) hz μ.weight
    μ.weight_nonneg μ.sum_weight d L hP hDzero⟩

end
end Isomerization
