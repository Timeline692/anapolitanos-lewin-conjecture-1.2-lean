import Isomerization.GroundMixedCubicCompressedSeparation
import Isomerization.GroundMixedCubicMeanReference

open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem cubicDipoleQuadrupoleAngularKernel_swap
    (e d₁ d₂ : Spatial) (Q₁ Q₂ : M) (p : Frames) :
    cubicDipoleQuadrupoleAngularKernel e d₂ d₁ Q₂ Q₁ p =
      -cubicDipoleQuadrupoleAngularKernel e d₁ d₂ Q₁ Q₂ p.swap := by
  simp only [cubicDipoleQuadrupoleAngularKernel, Prod.fst_swap, Prod.snd_swap, neg_sub]

/-- Equality of the literal cubic angular functions identifies the
dipole-left and quadrupole-right separated tests. -/
theorem cubicDipoleQuadrupoleAngularKernel_reverse_test_eq_of_proportional
    {a b : Type*} [Fintype a] [Fintype b]
    (axis₀ : UnitSpatialSphere)
    (D₁ D₂ : a → Spatial) (Q₁ Q₂ : a → M)
    (D₁' D₂' : b → Spatial) (Q₁' Q₂' : b → M)
    (hQ₂ : ∀ i, (Q₂ i)ᵀ = Q₂ i) (hQ₂' : ∀ i, (Q₂' i)ᵀ = Q₂' i)
    (c : ℝ) (L : Spatial →ₗ[ℝ] ℝ) (R : M →ₗ[ℝ] ℝ)
    (hProp : ∀ p,
      (∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p) =
        c * ∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p) :
    (∑ i, L (D₁ i) * R (Q₂ i)) = c * ∑ i, L (D₁' i) * R (Q₂' i) := by
  have hSwap (p : Frames) :
      (∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₂ i) (D₁ i) (Q₂ i) (Q₁ i) p) =
        c * ∑ i, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₂' i) (D₁' i) (Q₂' i) (Q₁' i) p := by
    have hLeft (i : a) := cubicDipoleQuadrupoleAngularKernel_swap axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p
    have hRight (i : b) := cubicDipoleQuadrupoleAngularKernel_swap axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p
    simp only [hLeft, hRight, Finset.sum_neg_distrib, hProp, mul_neg]
  have h := cubicDipoleQuadrupoleAngularKernel_ordered_test_eq_of_proportional axis₀
    D₂ D₁ Q₂ Q₁ D₂' D₁' Q₂' Q₁' hQ₂ hQ₂' c R L hSwap
  simpa only [mul_comm] using h

set_option maxHeartbeats 8000000 in
/-- A tensor ground state has strictly positive dipole-left and
quadrupole-right separated expectation against positive compressions. -/
theorem bodyFrameCubic_dipoleQuadrupole_test_pos_of_compressed
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0) (d : Spatial) (L : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hD : (bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d i : ℂ))).PosDef)
    (hQ : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) L v).PosDef) :
    let κ := Spins n × ((i × j) × (i × j))
    let f (l : κ) := bodyFrameProductWeightLeft S (fun ij : i × j => u ij.1) ψ ψ l.1 l.2
    let g (l : κ) := bodyFrameProductWeightRight S (fun ij : i × j => v ij.2) l.1 l.2
    let D := weightedMomentArray (bodyFrameChargeDipole m ν false Z₁) f 1
    let Q := weightedMomentArray (bodyFrameChargeQuadrupole m ν true Z₂) g (-1)
    0 < ∑ l : κ ⊕ κ, ⟪d, D l⟫_ℝ * L (Q l) := by
  intro κ f g D Q
  let A := bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
    u (fun i => (d i : ℂ))
  let B := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) L v
  let A' := compressedFragmentRealMomentTest (bodyFrameChargeDipole m ν false Z₁) (innerSL ℝ d)
    (fun ij : i × j => u ij.1)
  have hA : A' = fun a b : i × j => A a.1 b.1 :=
    compressedFragmentRealMomentTest_dipole_eq_pencil m ν false Z₁
      (fun ij : i × j => u ij.1) h₁ hNe₁ (fun ij => hu ij.1) d
  have hTest := bodyFrameWeightedMomentArray_separatedTest_eq_compressed
    (nuclearFragment m ν false) (nuclearFragment m ν true) Z₁ Z₂ S
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) ψ ψ
    (bodyFrameChargeDipole m ν false Z₁) (bodyFrameChargeQuadrupole m ν true Z₂)
    (innerSL ℝ d) L.toContinuousLinearMap h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) 1 2
    (continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ _)
    (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ _)
  have hTest' : (∑ l : κ ⊕ κ, ⟪d, D l⟫_ℝ * L (Q l)) = ∑ a : i × j, ∑ b : i × j,
      (conj (ψ a) * A' a b * ψ b * B a.2 b.2).re := hTest
  have hPos : 0 < ∑ a : i × j, ∑ b : i × j, (conj (ψ a) * A a.1 b.1 * ψ b * B a.2 b.2).re := by
    simp only [Complex.mul_re _ (_ : ℂ)]
    exact compressedMomentPair_real_test_pos A B hD hQ ψ hψ
  refine hPos.trans_eq ?_
  rw [hTest', hA]

set_option maxHeartbeats 9500000 in
/-- A physical cubic entrance cannot be a negative multiple of a mixed
product reference that tests positively on the same dipole-left and
quadrupole-right compressions. -/
theorem mixedProductGroundCubic_not_negativeProportional_of_dipoleQuadrupole_tests
    {n : ℕ} {i j i' j' a b : Type*}
    [Fintype i] [Fintype j] [Fintype i'] [Fintype j'] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (u' : i' → sobolevGraphClosure S.card) (v' : j' → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0)
    (z : a → i' → ℂ) (w : b → j' → ℂ) (α : a → ℝ) (β : b → ℝ)
    (axis₀ : UnitSpatialSphere) (d : Spatial) (L : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hv' : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v' j))
    (hD : (bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d i : ℂ))).PosDef)
    (hQ : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) L v).PosDef)
    (hDref : 0 < ⟪d, ∫ x, (∑ a, α a * fragmentCoefficientDensity u' (z a) x) •
      bodyFrameChargeDipole m ν false Z₁ x⟫_ℝ)
    (hQref : 0 < L (∫ x, (∑ b, β b * fragmentCoefficientDensity v' (w b) x) •
      bodyFrameChargeQuadrupole m ν true Z₂ x)) :
    let H (p : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (toIsometry p.1) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (toIsometry p.2) Z₂) S
      (fun ij : i × j => rotateClosedForm S.card (toIsometry p.1) (u ij.1))
      (fun ij : i × j => rotateClosedForm (n - S.card) (toIsometry p.2) (v ij.2))
      ψ ψ axis₀.val 3).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v' z w α β 3 axis₀
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p, H p = -c * P p := by
  intro H P
  rintro ⟨c, hc, hProp⟩
  let U₀ (ij : i × j) := u ij.1
  let V₀ (ij : i × j) := v ij.2
  let κ := Spins n × ((i × j) × (i × j))
  let f (i : κ) := bodyFrameProductWeightLeft S U₀ ψ ψ i.1 i.2
  let g (i : κ) := bodyFrameProductWeightRight S V₀ i.1 i.2
  let D₁ := weightedMomentArray (bodyFrameChargeDipole m ν false Z₁) f 1
  let D₂ := weightedMomentArray (bodyFrameChargeDipole m ν true Z₂) g (-1)
  let Q₁ := weightedMomentArray (bodyFrameChargeQuadrupole m ν false Z₁) f 1
  let Q₂ := weightedMomentArray (bodyFrameChargeQuadrupole m ν true Z₂) g (-1)
  let f' (x : Positions S.card) := ∑ a, α a * fragmentCoefficientDensity u' (z a) x
  let g' (x : Positions (n - S.card)) := ∑ b, β b * fragmentCoefficientDensity v' (w b) x
  let D₁' (_ : Unit) := ∫ x, f' x • bodyFrameChargeDipole m ν false Z₁ x
  let D₂' (_ : Unit) := ∫ x, g' x • bodyFrameChargeDipole m ν true Z₂ x
  let Q₁' (_ : Unit) := ∫ x, f' x • bodyFrameChargeQuadrupole m ν false Z₁ x
  let Q₂' (_ : Unit) := ∫ x, g' x • bodyFrameChargeQuadrupole m ν true Z₂ x
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  obtain ⟨_, hSym₂, hH⟩ := bodyFrameMultipoleMatrixCoefficient_third_re_eq_exactDipoleQuadrupole_of_ground
    m ν Z₁ Z₂ S U₀ V₀ ψ ψ axis₀.val he h₁ h₂ hN₁ hN₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  have hH' (p : Frames) :
      H p = ∑ i : κ ⊕ κ, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p := by
    have h := hH p
    change H p = (∑ i, coulombDipoleQuadrupoleBilinear axis₀.val (toIsometry p.1 (D₁ i))
      (rotateQuadrupole p.2 (Q₂ i))) +
      ∑ i, (-(coulombDipoleQuadrupoleBilinear axis₀.val).flip)
        (rotateQuadrupole p.1 (Q₁ i)) (toIsometry p.2 (D₂ i)) at h
    simpa only [cubicDipoleQuadrupoleAngularKernel, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.flip_apply, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] using h
  have hP' (p : Frames) :
      P p = ∑ i : Unit, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p := by
    simpa only [Fintype.sum_unique] using
      mixedProductGroundCubic_eq_meanAngularKernel m ν Z₁ Z₂ S u' v' z w α β axis₀
        h₁ h₂ hN₁ hN₂ hu' hv' p
  have hEq (p : Frames) :
      (∑ i : κ ⊕ κ, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p) =
        (-c) * ∑ i : Unit, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p :=
    (hH' p).symm.trans ((hProp p).trans (congrArg ((-c) * ·) (hP' p)))
  have hSym₂' (i : Unit) : (Q₂' i)ᵀ = Q₂' i :=
    (mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v' hv' w β).1
  have hTests := cubicDipoleQuadrupoleAngularKernel_reverse_test_eq_of_proportional axis₀
    D₁ D₂ Q₁ Q₂ D₁' D₂' Q₁' Q₂' (fun i => (hSym₂ i).1) hSym₂' (-c) (innerSL ℝ d).toLinearMap L hEq
  have hPos : 0 < ∑ i : κ ⊕ κ, ⟪d, D₁ i⟫_ℝ * L (Q₂ i) :=
    bodyFrameCubic_dipoleQuadrupole_test_pos_of_compressed m ν Z₁ Z₂ S u v ψ hψ d L
      h₁ h₂ hN₁.le hN₂.le hu hv hD hQ
  have hNeg : (-c) * (⟪d, D₁' ()⟫_ℝ * L (Q₂' ())) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hDref hQref)
  have hEq' : (∑ i : κ ⊕ κ, ⟪d, D₁ i⟫_ℝ * L (Q₂ i)) =
      (-c) * (⟪d, D₁' ()⟫_ℝ * L (Q₂' ())) := by simpa only [Fintype.sum_unique] using hTests
  exact (not_lt_of_ge hPos.le) (hEq'.trans_lt hNeg)

end Isomerization
