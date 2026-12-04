import Isomerization.GroundMixedAxialReferenceSelection
import Isomerization.GroundDipoleQuadrupoleMomentSeparation
import Isomerization.IndependentMixedCompressedMeans
import Isomerization.GroundMixedAxialDensityMoments

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- A trace-one positive density matrix is represented by a normalized
finite ensemble of coefficient vectors, simultaneously for every moment
in the given family. -/
theorem exists_groundCoefficientMixture_of_densityMatrix
    {a l : Type*} [Fintype a] (A : l → Matrix a a ℂ) (ρ : Matrix a a ℂ)
    (hρ : ρ.PosSemidef) (hTrace : ρ.trace = 1) :
    ∃ μ : GroundCoefficientMixture a, ∀ i,
      (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i) =
        mixedMomentExpectation A ρ i := by
  classical
  have h := (mem_convexHull_pureMomentExpectations_iff A (mixedMomentExpectation A ρ)).2
    ⟨ρ, hρ, hTrace, rfl⟩
  obtain ⟨κ, _, w, y, hw₀, hw₁, hy, hMean⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose z hz hzy using hy
  let I : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let μ : GroundCoefficientMixture a :=
    ⟨Fintype.card κ, fun j => w (I j), fun j => z (I j), fun j => hw₀ (I j),
      (I.sum_comp w).trans hw₁,
      fun j => by simpa only [Metric.mem_sphere, dist_zero_right] using hz (I j)⟩
  refine ⟨μ, fun i => ?_⟩
  change (∑ j, w (I j) * compressedMomentExpectation A (z (I j)) i) = _
  rw [I.sum_comp (fun j => w j * compressedMomentExpectation A (z j) i)]
  have hCoord := congrFun hMean i
  simpa only [hzy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hCoord

open private bodyFrameComplexAxialGroundMatrix_one_at_coordinate from Isomerization.GroundCapDipoleSeparation in
set_option maxHeartbeats 3000000 in
/-- Each Cartesian coordinate of the actual mixed dipole agrees with the
corresponding ensemble of compressed dipole matrix expectations. -/
theorem GroundCoefficientMixture.dipoleCoordinate_eq_expectation
    {k : ℕ} {a : Type*} [Fintype a] (μ : GroundCoefficientMixture a)
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i)) (i : Fin 3) :
    let A := bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u
    let D := ∫ x, (∑ j, μ.weight j * fragmentCoefficientDensity u (fun l => μ.coefficient j l) x) •
      bodyFrameChargeDipole m ν side Z x
    D i = ∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i := by
  intro A D
  let e (j : Fin 3) : ℂ := ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j : ℂ)
  have hAx := congrArg Complex.re (bodyFrameComplexAxialMixedMoment_one_eq_dipole
    m ν side Z hk hNe u hu μ.weight (fun j l => μ.coefficient j l) e)
  have hAx' : (bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      u μ.weight (fun j l => μ.coefficient j l) e 1).re = (complexCoulombAxial e D).re := hAx
  have hProjection : (complexCoulombAxial e D).re = D i := by
    unfold complexCoulombAxial
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_apply, hji]
    · simp
  rw [hProjection] at hAx'
  have hMatrix : bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      e 1 u = A i :=
    bodyFrameComplexAxialGroundMatrix_one_at_coordinate m ν side Z _ hk hNe u hu i
  have hEval (j : Fin μ.size) :
      (∑ ij : a × a, conj (μ.coefficient j ij.1) * A i ij.1 ij.2 * μ.coefficient j ij.2).re =
        compressedMomentExpectation A (μ.coefficient j) i := by
    change _ = (star (WithLp.ofLp (μ.coefficient j)) ⬝ᵥ
      A i *ᵥ WithLp.ofLp (μ.coefficient j)).re
    simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rfl
  rw [bodyFrameComplexAxialMixedMoment, Complex.re_sum] at hAx'
  simpa only [hMatrix, Complex.re_ofReal_mul, hEval] using hAx'.symm

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation in
set_option maxHeartbeats 4200000 in
/-- Each coordinate of the physical mixed traceless quadrupole agrees
with the ensemble of its compressed coordinate expectations. -/
theorem GroundCoefficientMixture.quadrupoleCoordinate_eq_expectation
    {k : ℕ} {a : Type*} [Fintype a] (μ : GroundCoefficientMixture a)
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (l : Fin 3 × Fin 3) :
    let K := bodyFrameChargeQuadrupole m ν side Z (k := k)
    let Q := ∫ x, (∑ j, μ.weight j * fragmentCoefficientDensity u (fun i => μ.coefficient j i) x) • K x
    Q l.1 l.2 = ∑ j, μ.weight j *
      compressedMomentExpectation (compressedFragmentQuadrupoleCoordinates K u) (μ.coefficient j) l := by
  intro K Q
  let F (j : Fin μ.size) (x : Positions k) := fragmentCoefficientDensity u (fun i => μ.coefficient j i) x • K x
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
  have hF (j : Fin μ.size) : Integrable (F j) := by
    simpa only [F, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul, one_mul]
      using integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu
        (fun _ : Unit => fun i => μ.coefficient j i) (fun _ => 1) K hCont hC 2 hGrowth
  have hQ : Q = ∑ j, μ.weight j • ∫ x, F j x := by
    have hPoint (x : Positions k) :
        (∑ j, μ.weight j * fragmentCoefficientDensity u (fun i => μ.coefficient j i) x) • K x =
          ∑ j, μ.weight j • F j x := by simp only [F, smul_smul, Finset.sum_smul]
    dsimp only [Q]
    simp_rw [hPoint, integral_finset_sum _ (fun j _ => (hF j).fun_smul (μ.weight j)), integral_smul]
  have hEntry (j : Fin μ.size) : (∫ x, F j x) l.1 l.2 =
      compressedMomentExpectation (compressedFragmentQuadrupoleCoordinates K u) (μ.coefficient j) l :=
    fragmentCoefficientDensity_integral_test_eq_compressed _ Z hk hNe u hu (fun i => μ.coefficient j i)
      K hCont hC hGrowth (quadrupoleCoordinateTest l)
  simp only [hQ, Matrix.sum_apply, Matrix.smul_apply, hEntry, smul_eq_mul]

end Isomerization
