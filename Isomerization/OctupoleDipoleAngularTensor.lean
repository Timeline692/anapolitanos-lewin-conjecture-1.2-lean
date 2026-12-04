import Isomerization.CapCubicMomentFaithfulness
import Isomerization.IndependentNullConeAngularTest
import Isomerization.PositiveCompressedMomentPair

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

noncomputable section
namespace Isomerization

local notation "CubicIndex" => Fin 3 × Fin 3 × Fin 3

/-- The expectation of the product of two fragment matrices in a fixed
joint state, viewed as a complex bilinear map. -/
def jointCompressedMomentExpectation {a b : Type*} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂ ℂ (fun A B => ∑ ij : (a × b) × (a × b),
    conj (ψ ij.1) * A ij.1.1 ij.2.1 * ψ ij.2 * B ij.1.2 ij.2.2) ?_ ?_ ?_ ?_
  · intro A A' B
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · intro c A B
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by ring
  · intro A B B'
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c A B
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by ring

theorem jointCompressedMomentExpectation_apply {a b : Type*} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    jointCompressedMomentExpectation ψ A B =
      ∑ ij : (a × b) × (a × b), conj (ψ ij.1) * A ij.1.1 ij.2.1 * ψ ij.2 * B ij.1.2 ij.2.2 := rfl

theorem jointCompressedMomentExpectation_re_pos {a b : Type*} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) (hψ : ψ ≠ 0) (A : Matrix a a ℂ) (B : Matrix b b ℂ)
    (hA : A.PosDef) (hB : B.PosDef) :
    0 < (jointCompressedMomentExpectation ψ A B).re := by
  rw [jointCompressedMomentExpectation_apply, Fintype.sum_prod_type]
  simp only [Complex.re_sum, Complex.mul_re _ (_ : ℂ)]
  exact compressedMomentPair_real_test_pos A B hA hB ψ hψ

theorem jointCompressedMomentExpectation_sum_smul
    {a b ι κ : Type*} [Fintype a] [Fintype b] [Fintype ι] [Fintype κ]
    (ψ : a × b → ℂ) (A : ι → Matrix a a ℂ) (B : κ → Matrix b b ℂ)
    (c : ι → ℂ) (d : κ → ℂ) :
    jointCompressedMomentExpectation ψ (∑ i, c i • A i) (∑ j, d j • B j) =
      ∑ i, ∑ j, (c i * d j) * jointCompressedMomentExpectation ψ (A i) (B j) := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The bihomogeneous polynomial of a tensor with cubic and linear
indices, evaluated at independent complex directions. -/
def cubicDipoleTensorValue (A : CubicIndex → Fin 3 → ℂ) (z w : Fin 3 → ℂ) : ℂ :=
  ∑ t : CubicIndex, ∑ l : Fin 3, (z t.1 * z t.2.1 * z t.2.2 * w l) * A t l

theorem cubicDipoleTensorValue_eq_pair_sub {a b : Type*} [Fintype a] [Fintype b]
    (ψ : a × b → ℂ) (A : CubicIndex → Matrix a a ℂ) (B : Fin 3 → Matrix b b ℂ)
    (C : CubicIndex → ℂ) (D : Fin 3 → ℂ) (c : ℂ) (z w : Fin 3 → ℂ) :
    cubicDipoleTensorValue (fun t l => jointCompressedMomentExpectation ψ (A t) (B l) - c * (C t * D l)) z w =
      jointCompressedMomentExpectation ψ (∑ t, (z t.1 * z t.2.1 * z t.2.2) • A t) (∑ l, w l • B l) -
        c * ((∑ t, (z t.1 * z t.2.1 * z t.2.2) * C t) * ∑ l, w l * D l) := by
  rw [jointCompressedMomentExpectation_sum_smul]
  simp only [cubicDipoleTensorValue, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset CubicIndex))]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring

theorem cubicDipoleTensorValue_smul (A : CubicIndex → Fin 3 → ℂ)
    (r s : ℂ) (z w : Fin 3 → ℂ) :
    cubicDipoleTensorValue A (r • z) (s • w) = r ^ 3 * s ^ 1 * cubicDipoleTensorValue A z w := by
  simp only [cubicDipoleTensorValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring

/-- A symmetric trace-free cubic with another linear index is determined
by its values on all pairs of independently rotated complex null axes. -/
theorem cubicDipoleTensor_eq_zero_of_independent_null_angular_values
    (A : CubicIndex → Fin 3 → ℂ)
    (hSwap₁ : ∀ i j k l, A (i, j, k) l = A (j, i, k) l)
    (hSwap₂ : ∀ i j k l, A (i, j, k) l = A (i, k, j) l)
    (hTrace : ∀ i l, ∑ j, A (i, j, j) l = 0)
    (hOrbit : ∀ U V : SpatialSO3,
      cubicDipoleTensorValue A
        (complexSpatialDualRotation U.toIsometry standardComplexNullDirection)
        (complexSpatialDualRotation V.toIsometry standardComplexNullDirection) = 0) :
    ∀ t l, A t l = 0 := by
  have hPairs := eq_zero_on_independent_complexNullCone_of_angular_eq_zero (cubicDipoleTensorValue A) 3 1
    (cubicDipoleTensorValue_smul A) hOrbit
  have hCubic (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) (l : Fin 3) :
      (∑ t : CubicIndex, z t.1 * z t.2.1 * z t.2.2 * A t l) = 0 := by
    refine linearMoment_coeff_eq_zero_of_complexNullCone
      (fun i => ∑ t : CubicIndex, z t.1 * z t.2.1 * z t.2.2 * A t i) (fun w hw => ?_) l
    calc
      _ = cubicDipoleTensorValue A z w := by
        unfold cubicDipoleTensorValue
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := hPairs z hz w hw
  rintro ⟨i, j, k⟩ l
  exact cubicMoment_coeff_eq_zero_of_complexNullCone (fun i j k => A (i, j, k) l)
    (fun i j k => hSwap₁ i j k l) (fun i j k => hSwap₂ i j k l) (fun i => hTrace i l)
    (fun z hz => by simpa only [Fintype.sum_prod_type] using hCubic z hz l) i j k

end Isomerization
