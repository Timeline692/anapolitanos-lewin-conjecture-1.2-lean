import Isomerization.GroundQuadrupoleMomentSeparation
import Mathlib.Data.Matrix.Basis

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation in
set_option maxHeartbeats 5500000 in
/-- A positive definite physical quadrupole test makes the common kernel
of the actual Cartesian quadrupole matrices trivial. -/
theorem eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (u : a → sobolevGraphClosure k) (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (z : a → ℂ) :
    let Q := bodyFrameChargeQuadrupole m ν side Z
    (compressedFragmentQuadrupoleTest Q L u).PosDef →
    (∀ l, compressedFragmentQuadrupoleCoordinates Q u l *ᵥ z = 0) →
    z = 0 := by
  intro Q hPos hKernel
  let coeff (l : Fin 3 × Fin 3) := L (Matrix.single l.1 l.2 (1 : ℝ))
  have hL : L = ∑ l, coeff l • quadrupoleCoordinateTest l := by
    apply LinearMap.ext
    intro X
    have hX : X = ∑ l : Fin 3 × Fin 3, X l.1 l.2 • Matrix.single l.1 l.2 (1 : ℝ) := by
      rw [Fintype.sum_prod_type]
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single X
    calc
      L X = L (∑ l : Fin 3 × Fin 3, X l.1 l.2 • Matrix.single l.1 l.2 (1 : ℝ)) := congrArg L hX
      _ = _ := by
        simp only [map_sum, map_smul, coeff, LinearMap.sum_apply, LinearMap.smul_apply,
          quadrupoleCoordinateTest, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
  have hKill : compressedFragmentQuadrupoleTest Q L u *ᵥ z = 0 := by
    rw [hL, compressedFragmentQuadrupoleTest_sum (nuclearFragment m ν side) Z hk hNe u hu Q
      hCont hC hGrowth coeff quadrupoleCoordinateTest]
    change (∑ l, coeff l • compressedFragmentQuadrupoleCoordinates Q u l) *ᵥ z = 0
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hKernel, smul_zero, Finset.sum_const_zero]
  by_contra hNonzero
  have hStrict := hPos.re_dotProduct_pos hNonzero
  change 0 < (star z ⬝ᵥ compressedFragmentQuadrupoleTest Q L u *ᵥ z).re at hStrict
  simp only [hKill, dotProduct_zero, Complex.zero_re, lt_irrefl] at hStrict

end Isomerization
