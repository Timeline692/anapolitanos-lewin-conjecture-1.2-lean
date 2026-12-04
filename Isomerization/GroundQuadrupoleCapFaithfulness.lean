import Isomerization.GroundCapQuadrupoleAxialMatrix
import Isomerization.GroundQuadrupoleTestKernel
import Isomerization.GroundMaximalMomentPositiveTests
import Isomerization.CapNullConeMomentFaithfulness

open MeasureTheory Matrix
open scoped BigOperators Matrix ComplexOrder

noncomputable section
namespace Isomerization

set_option warningAsError true

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation
open private fragmentQuadrupoleSpinEntry from Isomerization.GroundQuadrupoleSeparatedTest

set_option maxHeartbeats 5500000 in
/-- The compressed physical Cartesian quadrupole is a symmetric
traceless tensor of matrices. -/
theorem bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i)) :
    let Q := bodyFrameChargeQuadrupole m ν side Z
    let T (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates Q u (i, j)
    (∀ i j, T i j = T j i) ∧ ∑ i, T i i = 0 := by
  intro Q T
  have hSym (p : Positions k) : (Q p)ᵀ = Q p := SpatialSO3.transpose_chargeQuadrupoleTensor _ _
  have hTr (p : Positions k) : (Q p).trace = 0 := SpatialSO3.trace_chargeQuadrupoleTensor _ _
  refine ⟨?_, ?_⟩
  · intro i j
    ext r s : 1
    simp only [T, compressedFragmentQuadrupoleCoordinates, compressedFragmentQuadrupoleTest,
      fragmentQuadrupoleSpinEntry]
    refine Finset.sum_congr rfl fun t _ => integral_congr_ae (ae_of_all _ fun p => ?_)
    change _ * (Q p i j : ℂ) = _ * (Q p j i : ℂ)
    rw [show Q p i j = Q p j i from (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i) (hSym p))]
  · obtain ⟨hCont, C, hC, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
    let L := ∑ i : Fin 3, (1 : ℝ) • quadrupoleCoordinateTest (i, i)
    have hL (p : Positions k) : L (Q p) = 0 := by
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, one_smul, quadrupoleCoordinateTest,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag] using hTr p
    calc
      _ = compressedFragmentQuadrupoleTest Q L u := by
        simpa only [T, L, compressedFragmentQuadrupoleCoordinates, one_smul] using
          (compressedFragmentQuadrupoleTest_sum (nuclearFragment m ν side) Z hk hNe u hu Q
            hCont hC hGrowth (fun _ : Fin 3 => 1) (fun i => quadrupoleCoordinateTest (i, i))).symm
      _ = 0 := by
        ext r s : 1
        simp only [compressedFragmentQuadrupoleTest, fragmentQuadrupoleSpinEntry, hL,
          Complex.ofReal_zero, mul_zero, integral_zero, Finset.sum_const_zero, Matrix.zero_apply]

set_option maxHeartbeats 4500000 in
/-- A positive physical quadrupole test supplies a nonzero axial
quadrupole value somewhere on the cone whenever the family is nonempty. -/
theorem exists_bodyFrameAxialQuadrupole_nonzero_on_cone_of_posDef_test
    {k : ℕ} {a : Type*} [Fintype a] [Nonempty a] [DecidableEq a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (hL : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L u).PosDef) :
    ∃ e ∈ complexNullCone, bodyFrameComplexAxialGroundMatrix m ν side Z 1 e 2 u ≠ 0 := by
  by_contra! h
  let T (i j : Fin 3) := compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν side Z) u (i, j)
  obtain ⟨hSym, hTrace⟩ := bodyFrameCompressedQuadrupoleCoordinates_symm_trace_of_ground m ν side Z u hk hNe hu
  obtain ⟨i⟩ := ‹Nonempty a›
  let w : a → ℂ := Pi.single i 1
  have hCone (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      (∑ j, ∑ l, (e j * e l) • T j l) *ᵥ w = 0 := by
    have hEval := bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone
      m ν side Z u hk hNe hu e he
    rw [Fintype.sum_prod_type] at hEval
    rw [← hEval]
    change bodyFrameComplexAxialGroundMatrix m ν side Z 1 e 2 u *ᵥ w = 0
    rw [h e he, Matrix.zero_mulVec]
  have hT := quadraticMoment_mulVec_eq_zero_of_complexNullCone T w hSym hTrace hCone
  have hZero := eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel
    m ν side Z u hk hNe hu L w hL (fun p => hT p.1 p.2)
  exact one_ne_zero (by simpa only [w, Pi.single_eq_same, Pi.zero_apply] using congrFun hZero i)

/-- If the dipole matrices vanish, the positive maximal-order-two test
is already a pure quadrupole test. -/
theorem exists_posDef_quadrupole_test_of_zero_dipole_and_maximal_axial_order_two
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hD : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν side Z 1 u i = 0)
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 2, μ.axialMoment m ν side Z u e j = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν side Z u e 2 ≠ 0) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ,
      (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L u).PosDef := by
  obtain ⟨d, L, hP⟩ := exists_posDef_dipole_quadrupole_test_of_maximal_axial_order_two
    m ν side Z u hk hN hu hMax
  rw [bodyFrameDipoleGroundPencil_real_eq_sum] at hP
  change ((∑ i, d i • bodyFrameDipoleCartesianGroundMatrix m ν side Z 1 u i) +
    compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L u).PosDef at hP
  refine ⟨L, ?_⟩
  simpa only [hD, smul_zero, Finset.sum_const_zero, zero_add] using hP

end Isomerization
