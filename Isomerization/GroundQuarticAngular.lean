import Isomerization.BodyFrameMomentBounds
import Isomerization.BodyFrameQuarticCompression

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- Vanishing dipoles on a finite ground-space family means vanishing
spin-summed mixed dipole matrix entries. -/
def bodyFrameCompressedDipolesZero {k : ℕ} {ι : Type*} [Fintype ι]
    (D : Positions k → Spatial) (u : ι → sobolevGraphClosure k) (z z' : ι → ℂ) : Prop :=
  ∀ ij : ι × ι,
    (∑ s : Spins k, ∫ x, (bodyFrameFragmentProductWeight u z z' s ij x).re • D x) = 0 ∧
    (∑ s : Spins k, ∫ x, (bodyFrameFragmentProductWeight u z z' s ij x).im • D x) = 0

private theorem integrable_fragment_weighted_observable
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (m : Molecule) (Z : Configuration m) {k : ℕ} (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u : ι → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Z k (u i))
    (z z' : ι → ℂ) (K : Positions k → E) (d : ℕ)
    (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
    ∀ s : Spins k, ∀ ij : ι × ι,
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).re • K x) ∧
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).im • K x) := by
  obtain ⟨hCont, C, hC, hGrowth⟩ := hK
  intro s ij
  exact integrable_ground_weighted_multipole m Z hk hkN (u ij.1) (u ij.2)
    (hu ij.1) (hu ij.2) s (z ij.1) (z' ij.2) K hCont hC d hGrowth

set_option maxHeartbeats 4500000 in
/-- On a neutral isolated ground family with zero compressed dipoles, the
rotated fourth coefficient is the (2,2) quadrupole expectation. -/
theorem bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_expectation_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hDipoleZero₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁) u z z')
    (hDipoleZero₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂) v 1 1) :
      ∀ U : SpatialSO3 × SpatialSO3,
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 4).re =
          bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U := by
  intro U
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let D₁ : X → Spatial := bodyFrameChargeDipole m ν false Z₁
  let D₂ : Y → Spatial := bodyFrameChargeDipole m ν true Z₂
  let C₁ : X → Spatial := bodyFrameChargeQuarticFactor m ν false Z₁ U.1 e
  let C₂ : Y → Spatial := bodyFrameChargeQuarticFactor m ν true Z₂ U.2 e
  let Q₁ : X → M := bodyFrameChargeQuadrupole m ν false Z₁
  let Q₂ : Y → M := bodyFrameChargeQuadrupole m ν true Z₂
  let f := bodyFrameFragmentProductWeight u z z'
  let g := bodyFrameFragmentProductWeight v 1 1
  have hL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : X → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :=
    integrable_fragment_weighted_observable _ Z₁ h₁ hNeutral₁.le u hu z z' K d hK
  have hR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Y → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :=
    integrable_fragment_weighted_observable _ Z₂ h₂ hNeutral₂.le v hv 1 1 K d hK
  have hD₁ := hL (E := Spatial) D₁ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ _)
  have hD₂ := hR (E := Spatial) D₂ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ _)
  have hC₁ := hL (E := Spatial) C₁ 3
    (continuous_and_polynomialGrowth_bodyFrameQuarticFactor m ν false Z₁ _ U.1 e he)
  have hC₂ := hR (E := Spatial) C₂ 3
    (continuous_and_polynomialGrowth_bodyFrameQuarticFactor m ν true Z₂ _ U.2 e he)
  have hQ₁ := hL (E := M) Q₁ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ _)
  have hQ₂ := hR (E := M) Q₂ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ _)
  let innerMap : Spatial →L[ℝ] Spatial →L[ℝ] ℝ := innerSL ℝ
  let L₁ := innerMap.comp (toIsometry U.1).toLinearIsometry.toContinuousLinearMap
  let L₂ := (innerMap.flip.comp (toIsometry U.2).toLinearIsometry.toContinuousLinearMap).flip
  let F := coulombQuadrupoleBilinear e
  let LQ := (F.flip.comp (rotateQuadrupole U.2).toContinuousLinearMap).flip.comp
    (rotateQuadrupole U.1).toContinuousLinearMap
  let K (p : X × Y) := bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂
    (toIsometry U.1) (toIsometry U.2) (fun w => coulombMultipoleCoeff e w 4) p
  have hK (p : X × Y) : K p =
      (L₁ (D₁ p.1) (C₂ p.2) + L₂ (C₁ p.1) (D₂ p.2)) + LQ (Q₁ p.1) (Q₂ p.2) := by
    let q := fragmentPointCharge m ν false (n := S.card)
    let r := fragmentPointCharge m ν true (n := n - S.card)
    let a i := toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i)
    let b j := toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j)
    have hq : ∑ i, q i = 0 := by
      dsimp only [q]
      rw [fragmentPointCharge_sum, hNeutral₁, sub_self]
    have hr : ∑ j, r j = 0 := by
      dsimp only [r]
      rw [fragmentPointCharge_sum, hNeutral₂, sub_self]
    change chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (b j - a i) 4) = _
    rw [chargeCrossSum_quartic_of_neutral q r a b e hq hr,
      chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear q r a b e he]
    dsimp only [a, b]
    rw [chargeDipole_rotate, chargeDipole_rotate, chargeQuadrupoleTensor_rotate, chargeQuadrupoleTensor_rotate]
    rfl
  have hFull (s : Spins n) : Integrable (fun p : X × Y =>
      (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p) := by
    let t := electronicClusterSpinSplit S s
    have hInt (ij : ι × ι) : Integrable (fun p : X × Y =>
        (K p : ℂ) * (f t.1 ij p.1 * g t.2 ij p.2)) := by
      rw [Measure.volume_eq_prod]
      have hI₁ := integrable_bilinear_mul_complex_prod L₁ D₁ C₂ (f t.1 ij) (g t.2 ij)
        (hD₁ t.1 ij).1 (hD₁ t.1 ij).2 (hC₂ t.2 ij).1 (hC₂ t.2 ij).2
      have hI₂ := integrable_bilinear_mul_complex_prod L₂ C₁ D₂ (f t.1 ij) (g t.2 ij)
        (hC₁ t.1 ij).1 (hC₁ t.1 ij).2 (hD₂ t.2 ij).1 (hD₂ t.2 ij).2
      have hIQ := integrable_bilinear_mul_complex_prod LQ Q₁ Q₂ (f t.1 ij) (g t.2 ij)
        (hQ₁ t.1 ij).1 (hQ₁ t.1 ij).2 (hQ₂ t.2 ij).1 (hQ₂ t.2 ij).2
      simpa only [hK, Complex.ofReal_add, add_mul] using (hI₁.add hI₂).add hIQ
    refine (integrable_finset_sum Finset.univ (fun ij _ => hInt ij)).congr (ae_of_all _ fun p => ?_)
    have hWeight := bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2
    have hWeight' : conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p =
        ∑ ij : ι × ι, f t.1 ij p.1 * g t.2 ij p.2 := by
      simpa only [f, g, t, bodyFrameFragmentProductWeight, bodyFrameProductWeightLeft,
        bodyFrameProductWeightRight, Pi.one_apply, one_mul] using hWeight
    dsimp only
    rw [mul_assoc, hWeight', Finset.mul_sum]
  exact bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_quadrupoleExpectation
    m ν Z₁ Z₂ S u v z z' e U hNeutral₁ hNeutral₂ hD₁ hD₂ hC₁ hC₂
    hDipoleZero₁ hDipoleZero₂ hFull

/-- Existence form of the joint quadrupole representation of the rotated
fourth coefficient on exact neutral ground spinors. -/
theorem bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_joint_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hDipoleZero₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁) u z z')
    (hDipoleZero₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂) v 1 1) :
    let κ := Spins n × (ι × ι)
    ∃ A B : κ ⊕ κ → M,
      (∀ i, (A i)ᵀ = A i) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i, (B i)ᵀ = B i) ∧ (∀ i, (B i).trace = 0) ∧
      ∀ U : SpatialSO3 × SpatialSO3,
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 4).re =
          jointQuadrupoleAngular (coulombQuadrupoleBilinear e) A B U := by
  obtain ⟨A, B, hAS, hAT, hBS, hBT, hJoint⟩ :=
    bodyFrameQuadrupoleExpectation_eq_joint_of_ground m ν Z₁ Z₂ S u v z z' e he
      h₁ h₂ hNeutral₁.le hNeutral₂.le hu hv
  refine ⟨A, B, hAS, hAT, hBS, hBT, fun U => ?_⟩
  exact (bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_expectation_of_ground
    m ν Z₁ Z₂ S u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv
    hDipoleZero₁ hDipoleZero₂ U).trans (hJoint U)

end Isomerization
