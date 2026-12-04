import Isomerization.GroundProductMomentTest
import Isomerization.GroundMixedCubicReferenceTest
import Isomerization.GroundMixedProductReferenceSeparation
import Isomerization.GroundQuadrupoleSeparatedTest

open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

open private sum_dipole_spin_integral_eq_pencil from Isomerization.GroundMixedProductReferenceSeparation in
theorem compressedFragmentRealMomentTest_dipole_eq_pencil
    {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i)) (d : Spatial) :
    compressedFragmentRealMomentTest (bodyFrameChargeDipole m ν b Z) (innerSL ℝ d) u =
      bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u (fun l => (d l : ℂ)) :=
  Matrix.ext fun i j => sum_dipole_spin_integral_eq_pencil m ν b Z u hk hNe hu d i j

set_option maxHeartbeats 14000000 in
/-- The ordered quadrupole–dipole arrays of a tensor ground state
have a strictly positive separated expectation of positive compressed tests. -/
theorem bodyFrameCubic_quadrupoleDipole_test_pos_of_compressed
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0) (L : M →ₗ[ℝ] ℝ) (d : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hQ : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (d i : ℂ))).PosDef) :
    let κ := Spins n × ((i × j) × (i × j))
    let f (l : κ) := bodyFrameProductWeightLeft S (fun ij : i × j => u ij.1) ψ ψ l.1 l.2
    let g (l : κ) := bodyFrameProductWeightRight S (fun ij : i × j => v ij.2) l.1 l.2
    let Q := weightedMomentArray (bodyFrameChargeQuadrupole m ν false Z₁) f 1
    let D := weightedMomentArray (bodyFrameChargeDipole m ν true Z₂) g (-1)
    0 < ∑ l : κ ⊕ κ, L (Q l) * ⟪d, D l⟫_ℝ := by
  intro κ f g Q D
  let A := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u
  let B := bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
    v (fun i => (d i : ℂ))
  have hTest := bodyFrameWeightedMomentArray_separatedTest_eq_compressed
    (nuclearFragment m ν false) (nuclearFragment m ν true) Z₁ Z₂ S
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) ψ ψ
    (bodyFrameChargeQuadrupole m ν false Z₁) (bodyFrameChargeDipole m ν true Z₂)
    L.toContinuousLinearMap (innerSL ℝ d) h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) 2 1
    (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ _)
    (continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ _)
  let B₀ := compressedFragmentRealMomentTest (bodyFrameChargeDipole m ν true Z₂) (innerSL ℝ d)
    (fun ij : i × j => v ij.2)
  have hB : B₀ = fun a b : i × j => B a.2 b.2 :=
    compressedFragmentRealMomentTest_dipole_eq_pencil m ν true Z₂
      (fun ij : i × j => v ij.2) h₂ hNe₂ (fun ij => hv ij.2) d
  have hEq : (∑ l : κ ⊕ κ, L (Q l) * ⟪d, D l⟫_ℝ) = ∑ a : i × j, ∑ b : i × j,
      (conj (ψ a) * A a.1 b.1 * ψ b * B₀ a b).re := hTest
  have hPos : 0 < ∑ a : i × j, ∑ b : i × j, (conj (ψ a) * A a.1 b.1 * ψ b * B a.2 b.2).re := by
    simp only [Complex.mul_re _ (_ : ℂ)]
    exact compressedMomentPair_real_test_pos A B hQ hD ψ hψ
  refine hPos.trans_eq ?_
  rw [hEq, hB]

set_option maxHeartbeats 9500000 in
/-- The actual cubic entrance cannot be a negative multiple of a mixed
product reference whose body means test positively against the same
quadrupole-left and dipole-right compressions. -/
theorem mixedProductGroundCubic_not_negativeProportional_of_quadrupoleDipole_tests
    {n : ℕ} {i j i' j' a b : Type*}
    [Fintype i] [Fintype j] [Fintype i'] [Fintype j'] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (u' : i' → sobolevGraphClosure S.card) (v' : j' → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0)
    (z : a → i' → ℂ) (w : b → j' → ℂ) (α : a → ℝ) (β : b → ℝ)
    (axis₀ : UnitSpatialSphere) (L : M →ₗ[ℝ] ℝ) (d : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hv' : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v' j))
    (hQ : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (d i : ℂ))).PosDef)
    (hQref : 0 < L (∫ x, (∑ a, α a * fragmentCoefficientDensity u' (z a) x) •
      bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hDref : 0 < ⟪d, ∫ x, (∑ b, β b * fragmentCoefficientDensity v' (w b) x) •
      bodyFrameChargeDipole m ν true Z₂ x⟫_ℝ) :
    let H (p : SpatialSO3 × SpatialSO3) := (bodyFrameMultipoleMatrixCoefficient m ν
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
  obtain ⟨hSym₁, _, hH⟩ := bodyFrameMultipoleMatrixCoefficient_third_re_eq_exactDipoleQuadrupole_of_ground
    m ν Z₁ Z₂ S U₀ V₀ ψ ψ axis₀.val he h₁ h₂ hN₁ hN₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  have hH' (p : SpatialSO3 × SpatialSO3) :
      H p = ∑ i : κ ⊕ κ, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p := by
    have h := hH p
    change H p = (∑ i, coulombDipoleQuadrupoleBilinear axis₀.val (toIsometry p.1 (D₁ i))
      (rotateQuadrupole p.2 (Q₂ i))) +
      ∑ i, (-(coulombDipoleQuadrupoleBilinear axis₀.val).flip)
        (rotateQuadrupole p.1 (Q₁ i)) (toIsometry p.2 (D₂ i)) at h
    simpa only [cubicDipoleQuadrupoleAngularKernel, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.flip_apply, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] using h
  have hP' (p : SpatialSO3 × SpatialSO3) :
      P p = ∑ i : Unit, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p := by
    simpa only [cubicDipoleQuadrupoleAngularKernel, Fintype.sum_unique] using
      mixedProductGroundCubic_eq_dipoleQuadrupole_difference m ν Z₁ Z₂ S u' v' z w α β axis₀
        h₁ h₂ hN₁ hN₂ hu' hv' p.1 p.2
  have hEq (p : SpatialSO3 × SpatialSO3) :
      (∑ i : κ ⊕ κ, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁ i) (D₂ i) (Q₁ i) (Q₂ i) p) =
        (-c) * ∑ i : Unit, cubicDipoleQuadrupoleAngularKernel axis₀.val (D₁' i) (D₂' i) (Q₁' i) (Q₂' i) p :=
    (hH' p).symm.trans ((hProp p).trans (congrArg ((-c) * ·) (hP' p)))
  have hSym₁' (i : Unit) : (Q₁' i)ᵀ = Q₁' i :=
    (mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u' hu' z α).1
  have hTests := cubicDipoleQuadrupoleAngularKernel_ordered_test_eq_of_proportional axis₀
    D₁ D₂ Q₁ Q₂ D₁' D₂' Q₁' Q₂' (fun i => (hSym₁ i).1) hSym₁' (-c) L (innerSL ℝ d).toLinearMap hEq
  have hPos : 0 < ∑ i : κ ⊕ κ, L (Q₁ i) * ⟪d, D₂ i⟫_ℝ :=
    bodyFrameCubic_quadrupoleDipole_test_pos_of_compressed m ν Z₁ Z₂ S u v ψ hψ L d
      h₁ h₂ hN₁.le hN₂.le hu hv hQ hD
  have hNeg : (-c) * (L (Q₁' ()) * ⟪d, D₂' ()⟫_ℝ) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (mul_pos hQref hDref)
  have hEq' : (∑ i : κ ⊕ κ, L (Q₁ i) * ⟪d, D₂ i⟫_ℝ) =
      (-c) * (L (Q₁' ()) * ⟪d, D₂' ()⟫_ℝ) := by simpa only [Fintype.sum_unique] using hTests
  exact (not_lt_of_ge hPos.le) (hEq'.trans_lt hNeg)

end Isomerization
