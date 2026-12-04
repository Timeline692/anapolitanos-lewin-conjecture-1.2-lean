import Isomerization.GroundFrozenRightDipoleCapAlternative
import Isomerization.GroundCapQuadrupoleAxialMatrix

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
namespace Isomerization

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation
open private fragmentQuadrupoleSpinEntry from Isomerization.GroundQuadrupoleSeparatedTest
open private analyticOnNhd_finThreeCoordinate analyticOnNhd_quadraticMatrixMoment
  from Isomerization.CapMomentKernelStep

section Compression

variable {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))
  (d : Fin 3 → ℝ)
  (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ 1 v (fun i => (d i : ℂ))).PosDef)
  {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty) (z : a × b → ℂ)

local notation "H[" k "]" => (fun (e : UnitSpatialSphere) (w : a × b → ℂ) =>
  Complex.re (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun i : a × b => u (Prod.fst i))
    (fun i : a × b => v (Prod.snd i)) w w (Subtype.val e) k))

include h₁ h₂ hN₁ hN₂ hu hv hD hV hVne in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 13500000 in
/-- On the left dipole kernel, a nonpositive frozen cubic profile either
gives a negative quadrupole–dipole trial or puts all frozen slices in the
common kernel of the compressed left quadrupole. -/
theorem negative_groundCubic_trial_or_left_quadrupole_slices_zero_on_cap
    (hLow : ∀ e ∈ complexNullCone, ∀ j < 2, bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j u = 0)
    (hExp : ∀ e ∈ V, H[3] e z ≤ 0) :
    let Q := bodyFrameChargeQuadrupole m ν false Z₁
    (∃ e ∈ V, ∃ w, H[3] e w < 0) ∨
      (∀ j : b, ∀ i l : Fin 3,
        compressedFragmentQuadrupoleCoordinates Q u (i, l) *ᵥ (fun p => z (p, j)) = 0) := by
  intro Q
  let T (i l : Fin 3) := compressedFragmentQuadrupoleCoordinates Q u (i, l)
  let A (e : Fin 3 → ℂ) := ∑ i, ∑ l, (e i * e l) • T i l
  have hA (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 2 u = A e := by
    simpa only [A, T, Q, Fintype.sum_prod_type] using
      bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone m ν false Z₁ u h₁ hN₁ hu e he
  rcases negative_groundTrial_or_leftMoment_annihilates_slices_on_cap m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv
    d hD 1 A (analyticOnNhd_quadraticMatrixMoment T) hA hLow hV hVne z hExp with hNegative | hSlices
  · exact Or.inl hNegative
  · have hSym (p : Positions S.card) : (Q p)ᵀ = Q p := SpatialSO3.transpose_chargeQuadrupoleTensor _ _
    have hTr (p : Positions S.card) : (Q p).trace = 0 := SpatialSO3.trace_chargeQuadrupoleTensor _ _
    have hTSym (i l : Fin 3) : T i l = T l i := by
      ext r s : 1
      simp only [T, compressedFragmentQuadrupoleCoordinates, compressedFragmentQuadrupoleTest,
        fragmentQuadrupoleSpinEntry]
      refine Finset.sum_congr rfl fun t _ => integral_congr_ae (ae_of_all _ fun p => ?_)
      change _ * (Q p i l : ℂ) = _ * (Q p l i : ℂ)
      rw [show Q p i l = Q p l i from (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M l i) (hSym p))]
    obtain ⟨hCont, C, hC, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ S.card
    let L := ∑ i : Fin 3, (1 : ℝ) • quadrupoleCoordinateTest (i, i)
    have hL (p : Positions S.card) : L (Q p) = 0 := by
      simpa only [L, LinearMap.sum_apply, LinearMap.smul_apply, one_smul, quadrupoleCoordinateTest,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag] using hTr p
    have hTTrace : ∑ i, T i i = 0 := by
      calc
        _ = compressedFragmentQuadrupoleTest Q L u := by
          simpa only [T, L, compressedFragmentQuadrupoleCoordinates, one_smul] using
            (compressedFragmentQuadrupoleTest_sum (nuclearFragment m ν false) Z₁ h₁ hN₁ u hu Q
              hCont hC hGrowth (fun _ : Fin 3 => 1) (fun i => quadrupoleCoordinateTest (i, i))).symm
        _ = 0 := by
          ext r s : 1
          simp only [compressedFragmentQuadrupoleTest, fragmentQuadrupoleSpinEntry, hL,
            Complex.ofReal_zero, mul_zero, integral_zero, Finset.sum_const_zero, Matrix.zero_apply]
    exact Or.inr fun j i l => quadraticMoment_mulVec_eq_zero_of_complexNullCone T
      (fun p => z (p, j)) hTSym hTTrace (hSlices j) i l

include h₁ h₂ hN₁ hN₂ hu hv hD hV hVne in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 9500000 in
/-- With both lower left moments compressed to zero, the corresponding
quartic alternative either produces a negative octupole–dipole trial or
annihilates every frozen slice with all physical left octupole entries. -/
theorem negative_groundQuartic_trial_or_left_octupole_slices_zero_on_cap
    (hLow : ∀ e ∈ complexNullCone, ∀ j < 3, bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j u = 0)
    (hExp : ∀ e ∈ V, H[4] e z ≤ 0) :
    let T := bodyFrameSTFCubicGroundMatrix m ν false Z₁ 1 u
    (∃ e ∈ V, ∃ w, H[4] e w < 0) ∨
      (∀ l : b, ∀ i j k : Fin 3, T i j k *ᵥ (fun p => z (p, l)) = 0) := by
  intro T
  let A (e : Fin 3 → ℂ) := ∑ i, ∑ j, ∑ k, (e i * e j * e k) • T i j k
  have hAnalytic (p q : a) : AnalyticOnNhd ℂ (fun e => A e p q) univ := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.univ.analyticOnNhd_fun_sum fun i _ => Finset.univ.analyticOnNhd_fun_sum fun j _ =>
      Finset.univ.analyticOnNhd_fun_sum fun k _ => (((analyticOnNhd_finThreeCoordinate i).mul
        (analyticOnNhd_finThreeCoordinate j)).mul (analyticOnNhd_finThreeCoordinate k)).mul analyticOnNhd_const
  have hA (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 3 u = A e := by
    exact bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν false Z₁ 1 h₁ hN₁ u hu e he
  rcases negative_groundTrial_or_leftMoment_annihilates_slices_on_cap m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv
    d hD 2 A hAnalytic hA hLow hV hVne z hExp with hNegative | hSlices
  · exact Or.inl hNegative
  · exact Or.inr fun l i j k => cubicMoment_mulVec_eq_zero_of_complexNullCone T (fun p => z (p, l))
      (bodyFrameSTFCubicGroundMatrix_swapFirst m ν false Z₁ 1 u)
      (bodyFrameSTFCubicGroundMatrix_swapLast m ν false Z₁ 1 u)
      (bodyFrameSTFCubicGroundMatrix_trace m ν false Z₁ 1 h₁ hN₁ u hu)
      (hSlices l) i j k

end Compression

end Isomerization
