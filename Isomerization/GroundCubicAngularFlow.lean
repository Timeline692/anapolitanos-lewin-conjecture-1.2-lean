import Isomerization.CoulombDipoleQuadrupole
import Isomerization.DipoleQuadrupoleAngularFlow

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

/-- Real and imaginary parts of a complex weighted moment with a specified
sign on the imaginary part. -/
def weightedMomentArray {X I E : Type*} [MeasureSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : X → E) (f : I → X → ℂ) (imaginarySign : ℝ) : I ⊕ I → E :=
  Sum.elim (fun i => ∫ x, (f i x).re • A x) (fun i => imaginarySign • (∫ x, (f i x).im • A x))

private theorem weightedMomentArray_symm_tracefree {X I : Type*} [MeasureSpace X]
    (A : X → M) (f : I → X → ℂ) (c : ℝ)
    (hS : ∀ x, (A x)ᵀ = A x) (hT : ∀ x, (A x).trace = 0)
    (hf : ∀ i, Integrable (fun x => (f i x).re • A x) ∧ Integrable (fun x => (f i x).im • A x))
    (i : I ⊕ I) :
    (weightedMomentArray A f c i)ᵀ = weightedMomentArray A f c i ∧
      (weightedMomentArray A f c i).trace = 0 := by
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let tr : M →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have hInt (g : X → ℝ) (hg : Integrable (fun x => g x • A x)) :
      (∫ x, g x • A x)ᵀ = (∫ x, g x • A x) ∧ (∫ x, g x • A x).trace = 0 := by
    have hT' (x : X) : T (g x • A x) = g x • A x := by
      change (g x • A x)ᵀ = _
      rw [Matrix.transpose_smul, hS]
    have htr' (x : X) : tr (g x • A x) = 0 := by
      change (g x • A x).trace = 0
      rw [Matrix.trace_smul, hT, smul_zero]
    change T (∫ x, g x • A x) = _ ∧ tr (∫ x, g x • A x) = 0
    rw [← T.integral_comp_comm hg, ← tr.integral_comp_comm hg]
    simp only [hT', htr', integral_zero, and_self]
  rcases i with i | i
  · exact hInt _ (hf i).1
  · simp only [weightedMomentArray, Sum.elim_inr, Matrix.transpose_smul, Matrix.trace_smul,
      (hInt _ (hf i).2).1, (hInt _ (hf i).2).2, smul_zero, and_self]

private def addFlowEigenfunctions {eigenvalue : ℝ} {f g : Frames → ℝ}
    (hf : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue f)
    (hg : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue g) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue (f + g) := by
  refine ⟨fun k U => hf.d₁ k U + hg.d₁ k U, fun k U => hf.d₂ k U + hg.d₂ k U,
    hf.continuous_f.add hg.continuous_f, fun k => (hf.continuous_d₁ k).add (hg.continuous_d₁ k),
    fun k => (hf.continuous_d₂ k).add (hg.continuous_d₂ k), fun k U => (hf.first k U).add (hg.first k U),
    fun k U => (hf.second k U).add (hg.second k U), ?_⟩
  intro U
  simp only [mul_add, Finset.sum_add_distrib, hf.eigen, hg.eigen, Pi.add_apply]

set_option maxHeartbeats 7000000 in
/-- Factor the physical third multipole matrix coefficient into the two
signed dipole--quadrupole pairings of ground-space matrix elements. -/
theorem bodyFrameMultipoleMatrixCoefficient_third_re_eq_exactDipoleQuadrupole_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let κ := Spins n × (ι × ι)
    let f (i : κ) := bodyFrameProductWeightLeft S u z z' i.1 i.2
    let g (i : κ) := bodyFrameProductWeightRight S v i.1 i.2
    let a := weightedMomentArray (bodyFrameChargeDipole m ν false Z₁) f 1
    let b := weightedMomentArray (bodyFrameChargeDipole m ν true Z₂) g (-1)
    let A := weightedMomentArray (bodyFrameChargeQuadrupole m ν false Z₁) f 1
    let B := weightedMomentArray (bodyFrameChargeQuadrupole m ν true Z₂) g (-1)
    (∀ i, (A i)ᵀ = A i ∧ (A i).trace = 0) ∧
      (∀ i, (B i)ᵀ = B i ∧ (B i).trace = 0) ∧
      ∀ U : Frames,
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 3).re =
        (∑ i, coulombDipoleQuadrupoleBilinear e (toIsometry U.1 (a i)) (rotateQuadrupole U.2 (B i))) +
          (∑ i, (-(coulombDipoleQuadrupoleBilinear e).flip) (rotateQuadrupole U.1 (A i))
            (toIsometry U.2 (b i))) := by
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let κ := Spins n × (ι × ι)
  let D₁ : X → Spatial := bodyFrameChargeDipole m ν false Z₁
  let D₂ : Y → Spatial := bodyFrameChargeDipole m ν true Z₂
  let Q₁ : X → M := bodyFrameChargeQuadrupole m ν false Z₁
  let Q₂ : Y → M := bodyFrameChargeQuadrupole m ν true Z₂
  let f (i : κ) : X → ℂ := bodyFrameProductWeightLeft S u z z' i.1 i.2
  let g (i : κ) : Y → ℂ := bodyFrameProductWeightRight S v i.1 i.2
  have hL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : X → E) (d : ℕ) (hA : Continuous A ∧ ∃ C ≥ 0, ∀ x, ‖A x‖ ≤ C * (1 + ‖x‖) ^ d)
      (i : κ) : Integrable (fun x => (f i x).re • A x) ∧ Integrable (fun x => (f i x).im • A x) := by
    obtain ⟨hc, C, hC, hGrowth⟩ := hA
    exact integrable_ground_weighted_multipole _ Z₁ h₁ hNeutral₁.le _ _ (hu i.2.1) (hu i.2.2)
      (electronicClusterSpinSplit S i.1).1 (z i.2.1) (z' i.2.2) A hc hC d hGrowth
  have hR {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Y → E) (d : ℕ) (hA : Continuous A ∧ ∃ C ≥ 0, ∀ y, ‖A y‖ ≤ C * (1 + ‖y‖) ^ d)
      (i : κ) : Integrable (fun y => (g i y).re • A y) ∧ Integrable (fun y => (g i y).im • A y) := by
    obtain ⟨hc, C, hC, hGrowth⟩ := hA
    simpa only [g, bodyFrameProductWeightRight, one_mul] using
      integrable_ground_weighted_multipole _ Z₂ h₂ hNeutral₂.le _ _ (hv i.2.1) (hv i.2.2)
        (electronicClusterSpinSplit S i.1).2 1 1 A hc hC d hGrowth
  have hD₁ := hL D₁ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ _)
  have hD₂ := hR D₂ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ _)
  have hQ₁ := hL Q₁ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ _)
  have hQ₂ := hR Q₂ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ _)
  let a := weightedMomentArray D₁ f 1
  let b := weightedMomentArray D₂ g (-1)
  let A := weightedMomentArray Q₁ f 1
  let B := weightedMomentArray Q₂ g (-1)
  have hA (i : κ ⊕ κ) : (A i)ᵀ = A i ∧ (A i).trace = 0 :=
    weightedMomentArray_symm_tracefree Q₁ f 1 (fun _ => transpose_chargeQuadrupoleTensor _ _)
      (fun _ => trace_chargeQuadrupoleTensor _ _) hQ₁ i
  have hB (i : κ ⊕ κ) : (B i)ᵀ = B i ∧ (B i).trace = 0 :=
    weightedMomentArray_symm_tracefree Q₂ g (-1) (fun _ => transpose_chargeQuadrupoleTensor _ _)
      (fun _ => trace_chargeQuadrupoleTensor _ _) hQ₂ i
  let L := coulombDipoleQuadrupoleBilinear e
  let W (s : Spins n) (p : X × Y) :=
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have hW (s : Spins n) (p : X × Y) : W s p = ∑ ij : ι × ι, f (s, ij) p.1 * g (s, ij) p.2 :=
    bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2
  let g₁ (U : Frames) := ∑ i, L (toIsometry U.1 (a i)) (rotateQuadrupole U.2 (B i))
  let g₂ (U : Frames) := ∑ i, (-L.flip) (rotateQuadrupole U.1 (A i)) (toIsometry U.2 (b i))
  let H (U : Frames) :=
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
      (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
      (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 3).re
  have hEq : H = g₁ + g₂ := by
    funext U
    let U₁ := (toIsometry U.1).toLinearIsometry.toContinuousLinearMap
    let U₂ := (toIsometry U.2).toLinearIsometry.toContinuousLinearMap
    let V₁ := (rotateQuadrupole U.1).toContinuousLinearMap
    let V₂ := (rotateQuadrupole U.2).toContinuousLinearMap
    let F₁ := (L.flip.comp V₂).flip.comp U₁
    let F₂ := ((-L.flip).flip.comp U₂).flip.comp V₁
    let K (p : X × Y) := bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂
      (toIsometry U.1) (toIsometry U.2) (fun w => coulombMultipoleCoeff e w 3) p
    have hK (p : X × Y) : K p = F₁ (D₁ p.1) (Q₂ p.2) + F₂ (Q₁ p.1) (D₂ p.2) := by
      let q := fragmentPointCharge m ν false (n := S.card)
      let r := fragmentPointCharge m ν true (n := n - S.card)
      let x i := toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i)
      let y j := toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j)
      have hq : ∑ i, q i = 0 := by
        dsimp only [q]
        rw [fragmentPointCharge_sum, hNeutral₁, sub_self]
      have hr : ∑ j, r j = 0 := by
        dsimp only [r]
        rw [fragmentPointCharge_sum, hNeutral₂, sub_self]
      change chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 3) = _
      rw [chargeCrossSum_cubic_of_neutral q r x y e he hq hr]
      dsimp only [x, y]
      rw [chargeDipole_rotate, chargeDipole_rotate, chargeQuadrupoleTensor_rotate, chargeQuadrupoleTensor_rotate]
      rfl
    have hInt₁ (i : κ) : Integrable (fun p : X × Y =>
        (F₁ (D₁ p.1) (Q₂ p.2) : ℂ) * (f i p.1 * g i p.2)) := by
      rw [Measure.volume_eq_prod]
      exact integrable_bilinear_mul_complex_prod F₁ D₁ Q₂ (f i) (g i)
        (hD₁ i).1 (hD₁ i).2 (hQ₂ i).1 (hQ₂ i).2
    have hInt₂ (i : κ) : Integrable (fun p : X × Y =>
        (F₂ (Q₁ p.1) (D₂ p.2) : ℂ) * (f i p.1 * g i p.2)) := by
      rw [Measure.volume_eq_prod]
      exact integrable_bilinear_mul_complex_prod F₂ Q₁ D₂ (f i) (g i)
        (hQ₁ i).1 (hQ₁ i).2 (hD₂ i).1 (hD₂ i).2
    have hFull (s : Spins n) : Integrable (fun p : X × Y => (K p : ℂ) * W s p) := by
      simp_rw [hW, hK, Finset.mul_sum, Complex.ofReal_add, add_mul]
      exact integrable_finset_sum _ (fun ij _ => (hInt₁ (s, ij)).add (hInt₂ (s, ij)))
    have hIntRe (i : κ) : Integrable (fun p : X × Y =>
        (F₁ (D₁ p.1) (Q₂ p.2) + F₂ (Q₁ p.1) (D₂ p.2)) * (f i p.1 * g i p.2).re) := by
      simpa only [Pi.add_apply, RCLike.re_eq_complex_re, Complex.add_re, Complex.re_ofReal_mul,
        add_mul] using ((hInt₁ i).add (hInt₂ i)).re
    change H U = _
    unfold H
    rw [bodyFrameMultipoleMatrixCoefficient_rotate]
    change (∑ s : Spins n, ∫ p : X × Y,
      (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re = _
    simp_rw [mul_assoc]
    change (∑ s : Spins n, ∫ p : X × Y, (K p : ℂ) * W s p).re = g₁ U + g₂ U
    simp only [Complex.re_sum, g₁, g₂, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    change _ = ∑ i : Spins n × (ι × ι),
      ((F₁ (a (.inl i)) (B (.inl i)) + F₁ (a (.inr i)) (B (.inr i))) +
        (F₂ (A (.inl i)) (b (.inl i)) + F₂ (A (.inr i)) (b (.inr i))))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    have hIntegral := integral_re (hFull s)
    simp only [RCLike.re_eq_complex_re] at hIntegral
    rw [← hIntegral]
    simp only [hW, hK, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    rw [integral_finset_sum _ fun ij _ => hIntRe (s, ij)]
    apply Finset.sum_congr rfl
    intro ij _
    simp_rw [add_mul]
    rw [integral_add]
    · rw [Measure.volume_eq_prod,
        integral_bilinear_mul_re_prod F₁ D₁ Q₂ (f (s, ij)) (g (s, ij))
          (hD₁ (s, ij)).1 (hD₁ (s, ij)).2 (hQ₂ (s, ij)).1 (hQ₂ (s, ij)).2,
        integral_bilinear_mul_re_prod F₂ Q₁ D₂ (f (s, ij)) (g (s, ij))
          (hQ₁ (s, ij)).1 (hQ₁ (s, ij)).2 (hD₂ (s, ij)).1 (hD₂ (s, ij)).2]
      change F₁ _ _ - F₁ _ _ + (F₂ _ _ - F₂ _ _) =
        (F₁ (a (.inl (s, ij))) (B (.inl (s, ij))) + F₁ (a (.inr (s, ij))) (B (.inr (s, ij)))) +
        (F₂ (A (.inl (s, ij))) (b (.inl (s, ij))) + F₂ (A (.inr (s, ij))) (b (.inr (s, ij))))
      simp only [a, B, A, b, weightedMomentArray, Sum.elim_inl, Sum.elim_inr,
        one_smul, neg_smul, map_neg, sub_eq_add_neg]
    · simpa only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul] using (hInt₁ (s, ij)).re
    · simpa only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul] using (hInt₂ (s, ij)).re
  exact ⟨hA, hB, congrFun hEq⟩

/-- Existence form of the physical third multipole dipole--quadrupole factorization. -/
theorem bodyFrameMultipoleMatrixCoefficient_third_re_eq_dipoleQuadrupole_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let κ := Spins n × (ι × ι)
    ∃ (a b : κ ⊕ κ → Spatial) (A B : κ ⊕ κ → M),
      (∀ i, (A i)ᵀ = A i ∧ (A i).trace = 0) ∧
      (∀ i, (B i)ᵀ = B i ∧ (B i).trace = 0) ∧
      ∀ U : Frames,
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 3).re =
        (∑ i, coulombDipoleQuadrupoleBilinear e (toIsometry U.1 (a i)) (rotateQuadrupole U.2 (B i))) +
          (∑ i, (-(coulombDipoleQuadrupoleBilinear e).flip) (rotateQuadrupole U.1 (A i))
            (toIsometry U.2 (b i))) := by
  exact ⟨_, _, _, _, bodyFrameMultipoleMatrixCoefficient_third_re_eq_exactDipoleQuadrupole_of_ground
    m ν Z₁ Z₂ S u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv⟩

/-- The two physical mixed dipole--quadrupole bidegrees have the same
weighted product rotation eigenvalue. -/
def bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (fun U : Frames =>
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 3).re) := by
  apply Classical.choice
  obtain ⟨a, b, A, B, hA, hB, hEq⟩ :=
    bodyFrameMultipoleMatrixCoefficient_third_re_eq_dipoleQuadrupole_of_ground
      m ν Z₁ Z₂ S u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv
  rw [funext hEq]
  let L := coulombDipoleQuadrupoleBilinear e
  exact ⟨addFlowEigenfunctions
    (AngularFlowEigenfunction.sum fun i => dipoleQuadrupole_flowEigenfunction L (a i) (B i) (hB i).1 (hB i).2)
    (AngularFlowEigenfunction.sum fun i => quadrupoleDipole_flowEigenfunction (-L.flip) (A i) (b i) (hA i).1 (hA i).2)⟩

end Isomerization
