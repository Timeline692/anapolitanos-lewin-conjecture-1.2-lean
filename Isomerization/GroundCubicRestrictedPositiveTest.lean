import Isomerization.GroundMaximalCubicMomentTest
import Isomerization.GroundSTFCubicBasisChange

open MeasureTheory
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "CubicIndex" => Fin 3 × Fin 3 × Fin 3
local notation "TestIndex" => (Fin 3 ⊕ (Fin 3 × Fin 3)) ⊕ CubicIndex

open private groundMixtureComplexExpectation groundMixtureComplexExpectation_eq_real
  from Isomerization.GroundMaximalCubicMomentTest in
set_option maxHeartbeats 10000000 in
/-- The leading rank-three test is positive definite on the actual
compressed ground family on which ranks one and two vanish, and gives
a positive scalar test of the rank-three mean of any ambient reference
mixture with zero lower means. -/
theorem exists_common_cubic_test_of_maximal_axial_order_three
    {k : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j))
    (hV : Vᴴ * V = 1) (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hDipole : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      u i * V = 0)
    (hQuadrupole : ∀ l, Vᴴ * compressedFragmentQuadrupoleCoordinates
      (bodyFrameChargeQuadrupole m ν side Z) u l * V = 0)
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ j < 3, μ.axialMoment m ν side Z u e j = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν side Z u e 3 ≠ 0)
    (μ : GroundCoefficientMixture a)
    (hLow : ∀ e ∈ complexNullCone, ∀ j < 3, μ.axialMoment m ν side Z u e j = 0) :
    let Cu (l : CubicIndex) :=
      bodyFrameSTFCubicGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u l.1 l.2.1 l.2.2
    let Cv (l : CubicIndex) :=
      bodyFrameSTFCubicGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) v l.1 l.2.1 l.2.2
    ∃ c : CubicIndex → ℝ, (∑ l, c l • Cv l).PosDef ∧
      0 < ∑ l, c l * ∑ j, μ.weight j * compressedMomentExpectation Cu (μ.coefficient j) l := by
  intro Cu Cv
  let A := bodyFrameDipoleQuadrupoleCubicGroundCoordinates m ν side Z u
  let E := groundMixtureComplexExpectation μ
  obtain ⟨c, hc⟩ := exists_posDef_dipole_quadrupole_cubic_test_of_maximal_axial_order_three
    m ν side Z u hk hN hu hMax
  have hPos : (∑ i, c i • A i).PosDef := hc
  have hInjective : Function.Injective V.mulVec := by
    apply Function.LeftInverse.injective (g := Vᴴ.mulVec)
    intro x
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hProjected := hPos.conjTranspose_mul_mul_same hInjective
  have hD (i : Fin 3) : Vᴴ * A (.inl (.inl i)) * V = 0 := by
    change Vᴴ * bodyFrameDipoleCartesianGroundMatrix m ν side Z
      (LinearIsometryEquiv.refl ℝ Spatial) u i * V = 0
    rw [Matrix.mul_assoc, hDipole, Matrix.mul_zero]
  have hQ (l : Fin 3 × Fin 3) : Vᴴ * A (.inl (.inr l)) * V = 0 := hQuadrupole l
  have hC (l : CubicIndex) : Vᴴ * A (.inr l) * V = Cv l :=
    (bodyFrameSTFCubicGroundMatrix_basisCombination m ν side Z _ u v V hFamily hk hN.le hu hv
      l.1 l.2.1 l.2.2).symm
  have hLower (i : Fin 3 ⊕ (Fin 3 × Fin 3)) : Vᴴ * A (.inl i) * V = 0 := by cases i with
    | inl i => exact hD i
    | inr l => exact hQ l
  have hCubicPos : (∑ l : CubicIndex, c (.inr l) • Cv l).PosDef := by
    have hProjEq : Vᴴ * (∑ i, c i • A i) * V = ∑ l : CubicIndex, c (.inr l) • Cv l := by
      calc
        _ = ∑ i, c i • (Vᴴ * A i * V) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = _ := by
          rw [Fintype.sum_sum_type]
          simp only [hLower, hC, smul_zero, Finset.sum_const_zero, zero_add]
    exact hProjEq ▸ hProjected
  have hwPos : ∃ j, 0 < μ.weight j := by
    by_contra! h
    have hNonpos : (∑ j, μ.weight j) ≤ 0 := Finset.sum_nonpos fun j _ => h j
    rw [μ.sum_weight] at hNonpos
    norm_num at hNonpos
  obtain ⟨j₀, hj₀⟩ := hwPos
  have hz (j : Fin μ.size) : WithLp.ofLp (μ.coefficient j) ≠ 0 := by
    intro he
    have hz₀ : μ.coefficient j = 0 := (WithLp.equiv 2 _).injective he
    exact zero_ne_one (by simpa only [hz₀, norm_zero] using μ.norm_coefficient j)
  let total := ∑ i, c i • A i
  have hUnit (j : Fin μ.size) :
      0 < compressedMomentExpectation (fun _ : Unit => total) (μ.coefficient j) () :=
    hPos.re_dotProduct_pos (hz j)
  have hEPos : 0 < (E total).re := by
    have hEval := groundMixtureComplexExpectation_eq_real μ (fun _ : Unit => total) () hPos.1
    change E total = _ at hEval
    rw [hEval, Complex.ofReal_re]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (μ.weight_nonneg j) (hUnit j).le)
      ⟨j₀, Finset.mem_univ _, mul_pos hj₀ (hUnit j₀)⟩
  have hHermitian (i : TestIndex) : (A i).IsHermitian := by
    rcases i with (j | l) | ⟨i, j, l⟩
    · exact bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν side Z _ u j
    · exact compressedFragmentQuadrupoleTest_isHermitian (bodyFrameChargeQuadrupole m ν side Z)
        (Matrix.entryLinearMap ℝ ℝ l.1 l.2) u
    · exact bodyFrameSTFCubicGroundMatrix_isHermitian m ν side Z _ u i j l
  have hByComponent (i : TestIndex) : E (A i) =
      ((∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i : ℝ) : ℂ) :=
    groundMixtureComplexExpectation_eq_real μ A i (hHermitian i)
  have hExpand : (E total).re =
      ∑ i, c i * ∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) i := by
    have hScale (i : TestIndex) : E (c i • A i) = (c i : ℂ) * E (A i) := by
      change E ((c i : ℂ) • A i) = _
      exact E.map_smul _ _
    simp only [total, map_sum, Complex.re_sum, hScale, hByComponent,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have hDzero := mixedBodyFrameChargeDipole_eq_zero_of_axial m ν side Z hk hN.le u hu
    μ.weight (fun j i => μ.coefficient j i) (fun e he => hLow e he 1 (by decide))
  have hQzero := mixedBodyFrameChargeQuadrupole_eq_zero_of_axial m ν side Z hk hN.le u hu
    μ.weight (fun j i => μ.coefficient j i) (fun e he => hLow e he 2 (by decide))
  have hRefD (i : Fin 3) :
      (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) (.inl (.inl i))) = 0 :=
    (μ.dipoleCoordinate_eq_expectation m ν side Z u hk hN.le hu i).symm.trans
      (by rw [hDzero]; rfl)
  have hRefQ (l : Fin 3 × Fin 3) :
      (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) (.inl (.inr l))) = 0 :=
    (μ.quadrupoleCoordinate_eq_expectation m ν side Z u hk hN.le hu l).symm.trans
      (by rw [hQzero]; rfl)
  have hRefLower (i : Fin 3 ⊕ (Fin 3 × Fin 3)) :
      (∑ j, μ.weight j * compressedMomentExpectation A (μ.coefficient j) (.inl i)) = 0 := by cases i with
    | inl i => exact hRefD i
    | inr l => exact hRefQ l
  rw [hExpand, Fintype.sum_sum_type] at hEPos
  refine ⟨fun l => c (.inr l), hCubicPos, ?_⟩
  simpa only [hRefLower, mul_zero, Finset.sum_const_zero, zero_add] using hEPos

end Isomerization
