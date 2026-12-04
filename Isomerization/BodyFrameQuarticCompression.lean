import Isomerization.BodyFrameQuadrupoleExpectation

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

open SpatialSO3

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A product matrix entry in one fragment's spin and position coordinates. -/
def bodyFrameFragmentProductWeight {k : ℕ} (u : ι → sobolevGraphClosure k)
    (z z' : ι → ℂ) (s : Spins k) (ij : ι × ι) (x : Positions k) : ℂ :=
  conj (z ij.1 * (u ij.1).val (s, none) x) * (z' ij.2 * (u ij.2).val (s, none) x)

def bodyFrameChargeDipole (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ} (p : Positions k) : Spatial :=
  chargeDipole (fragmentPointCharge m ν d) (bodyFrameChargePosition m ν d Z p)

/-- The charged cubic vector paired with the opposite fragment's dipole. -/
def bodyFrameChargeQuarticFactor (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ} (U : SpatialSO3) (e : Spatial)
    (p : Positions k) : Spatial :=
  ∑ j, fragmentPointCharge m ν d j •
    coulombQuarticDipoleFactor e (toIsometry U (bodyFrameChargePosition m ν d Z p j))

private theorem sum_spin_integral_weightedInner
    {X Y σ τ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype σ] [Fintype τ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (D : X → Spatial) (F : Y → Spatial) (f : σ → X → ℂ) (g : τ → Y → ℂ)
    (hf : ∀ s, Integrable (fun x => (f s x).re • D x) μ ∧
      Integrable (fun x => (f s x).im • D x) μ)
    (hg : ∀ t, Integrable (fun y => (g t y).re • F y) ν ∧
      Integrable (fun y => (g t y).im • F y) ν) :
    (∑ st : σ × τ, ∫ p : X × Y, ⟪D p.1, F p.2⟫_ℝ *
      (f st.1 p.1 * g st.2 p.2).re ∂μ.prod ν) =
      ⟪∑ s, ∫ x, (f s x).re • D x ∂μ, ∑ t, ∫ y, (g t y).re • F y ∂ν⟫_ℝ -
        ⟪∑ s, ∫ x, (f s x).im • D x ∂μ, ∑ t, ∫ y, (g t y).im • F y ∂ν⟫_ℝ := by
  have hPair (s : σ) (t : τ) :
      (∫ p : X × Y, ⟪D p.1, F p.2⟫_ℝ * (f s p.1 * g t p.2).re ∂μ.prod ν) =
        ⟪∫ x, (f s x).re • D x ∂μ, ∫ y, (g t y).re • F y ∂ν⟫_ℝ -
          ⟪∫ x, (f s x).im • D x ∂μ, ∫ y, (g t y).im • F y ∂ν⟫_ℝ :=
    integral_bilinear_mul_re_prod (innerSL ℝ) D F (f s) (g t) (hf s).1 (hf s).2 (hg t).1 (hg t).2
  rw [Fintype.sum_prod_type]
  simp only [hPair, Finset.sum_sub_distrib, sum_inner, inner_sum]
  congr 1 <;> exact Finset.sum_comm

private theorem integral_weighted_isometry {X : Type*} [MeasureSpace X]
    (U : SpatialSO3) (D : X → Spatial) (a : X → ℝ) (ha : Integrable (fun x => a x • D x)) :
    Integrable (fun x => a x • toIsometry U (D x)) ∧
      (∫ x, a x • toIsometry U (D x)) = toIsometry U (∫ x, a x • D x) := by
  let L := (toIsometry U).toLinearIsometry.toContinuousLinearMap
  have hEq (x : X) : L (a x • D x) = a x • toIsometry U (D x) := map_smul L _ _
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_apply, hEq] using L.integrable_comp ha
  · simpa only [Function.comp_apply, hEq] using L.integral_comp_comm ha

private theorem sum_integral_weighted_isometry {X σ : Type*} [MeasureSpace X] [Fintype σ]
    (U : SpatialSO3) (D : X → Spatial) (a : σ → X → ℝ)
    (ha : ∀ s, Integrable (fun x => a s x • D x)) :
    (∑ s, ∫ x, a s x • toIsometry U (D x)) = toIsometry U (∑ s, ∫ x, a s x • D x) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun s _ => (integral_weighted_isometry U D (a s) (ha s)).2)

set_option maxHeartbeats 3500000 in
/-- The neutral fourth Coulomb coefficient of the rotated product matrix
equals its (2,2) expectation when both spin-summed compressed dipoles vanish.
The mixed (1,3) and (3,1) terms vanish only after the electronic integrations. -/
theorem bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_quadrupoleExpectation
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (U : SpatialSO3 × SpatialSO3)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hDipoleInt₁ : ∀ (s : Spins S.card) (ij : ι × ι),
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).re •
        bodyFrameChargeDipole m ν false Z₁ x) ∧
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).im •
        bodyFrameChargeDipole m ν false Z₁ x))
    (hDipoleInt₂ : ∀ (s : Spins (n - S.card)) (ij : ι × ι),
      Integrable (fun y => (bodyFrameFragmentProductWeight v 1 1 s ij y).re •
        bodyFrameChargeDipole m ν true Z₂ y) ∧
      Integrable (fun y => (bodyFrameFragmentProductWeight v 1 1 s ij y).im •
        bodyFrameChargeDipole m ν true Z₂ y))
    (hCubicInt₁ : ∀ (s : Spins S.card) (ij : ι × ι),
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).re •
        bodyFrameChargeQuarticFactor m ν false Z₁ U.1 e x) ∧
      Integrable (fun x => (bodyFrameFragmentProductWeight u z z' s ij x).im •
        bodyFrameChargeQuarticFactor m ν false Z₁ U.1 e x))
    (hCubicInt₂ : ∀ (s : Spins (n - S.card)) (ij : ι × ι),
      Integrable (fun y => (bodyFrameFragmentProductWeight v 1 1 s ij y).re •
        bodyFrameChargeQuarticFactor m ν true Z₂ U.2 e y) ∧
      Integrable (fun y => (bodyFrameFragmentProductWeight v 1 1 s ij y).im •
        bodyFrameChargeQuarticFactor m ν true Z₂ U.2 e y))
    (hDipoleZero₁ : ∀ ij : ι × ι,
      (∑ s : Spins S.card, ∫ x, (bodyFrameFragmentProductWeight u z z' s ij x).re •
        bodyFrameChargeDipole m ν false Z₁ x) = 0 ∧
      (∑ s : Spins S.card, ∫ x, (bodyFrameFragmentProductWeight u z z' s ij x).im •
        bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hDipoleZero₂ : ∀ ij : ι × ι,
      (∑ s : Spins (n - S.card), ∫ y, (bodyFrameFragmentProductWeight v 1 1 s ij y).re •
        bodyFrameChargeDipole m ν true Z₂ y) = 0 ∧
      (∑ s : Spins (n - S.card), ∫ y, (bodyFrameFragmentProductWeight v 1 1 s ij y).im •
        bodyFrameChargeDipole m ν true Z₂ y) = 0)
    (hFull : ∀ s : Spins n, Integrable (fun p : Positions S.card × Positions (n - S.card) =>
      (bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ (toIsometry U.1) (toIsometry U.2)
        (fun w => coulombMultipoleCoeff e w 4) p : ℂ) *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p)) :
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
      (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
      (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 4).re =
        bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U := by
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let D₁ (x : X) := toIsometry U.1 (bodyFrameChargeDipole m ν false Z₁ x)
  let D₂ (y : Y) := toIsometry U.2 (bodyFrameChargeDipole m ν true Z₂ y)
  let C₁ := bodyFrameChargeQuarticFactor m ν false Z₁ U.1 e (k := S.card)
  let C₂ := bodyFrameChargeQuarticFactor m ν true Z₂ U.2 e (k := n - S.card)
  let f := bodyFrameFragmentProductWeight u z z'
  let g := bodyFrameFragmentProductWeight v 1 1
  let spin := electronicClusterSpinSplit S
  let W (s : Spins n) (w : X × Y) :=
    conj (bodyFrameProductSumValue S u v z s w) * bodyFrameProductSumValue S u v z' s w
  let K (p : X × Y) := bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ (toIsometry U.1) (toIsometry U.2)
    (fun w => coulombMultipoleCoeff e w 4) p
  let J (p : X × Y) :=
    chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true) (fun i j =>
      coulombQuadrupolePairKernel e (toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i))
        (toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j)))
  have hK (p : X × Y) : K p = (⟪D₁ p.1, C₂ p.2⟫_ℝ + ⟪C₁ p.1, D₂ p.2⟫_ℝ) + J p := by
    have hq : (∑ i : FragmentChargeIndex m ν false S.card, fragmentPointCharge m ν false i) = 0 := by
      rw [fragmentPointCharge_sum, hNeutral₁, sub_self]
    have hr : (∑ j : FragmentChargeIndex m ν true (n - S.card), fragmentPointCharge m ν true j) = 0 := by
      rw [fragmentPointCharge_sum, hNeutral₂, sub_self]
    change chargeCrossSum _ _ (fun i j => coulombMultipoleCoeff e
      (toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j) -
        toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i)) 4) = _
    rw [chargeCrossSum_quartic_of_neutral _ _ _ _ e hq hr, chargeDipole_rotate, chargeDipole_rotate]
    rfl
  have hF (s : Spins n) (p : X × Y) :
      W s p = ∑ ij : ι × ι, f (spin s).1 ij p.1 * g (spin s).2 ij p.2 := by
    simpa only [spin, W, f, g, bodyFrameFragmentProductWeight, bodyFrameProductWeightLeft,
      bodyFrameProductWeightRight, Pi.one_apply, one_mul] using
      bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2
  have hLeft (s : Spins S.card) (ij : ι × ι) :
      Integrable (fun x => (f s ij x).re • D₁ x) ∧ Integrable (fun x => (f s ij x).im • D₁ x) :=
    ⟨(integral_weighted_isometry U.1 _ _ (hDipoleInt₁ s ij).1).1,
      (integral_weighted_isometry U.1 _ _ (hDipoleInt₁ s ij).2).1⟩
  have hRight (s : Spins (n - S.card)) (ij : ι × ι) :
      Integrable (fun y => (g s ij y).re • D₂ y) ∧ Integrable (fun y => (g s ij y).im • D₂ y) :=
    ⟨(integral_weighted_isometry U.2 _ _ (hDipoleInt₂ s ij).1).1,
      (integral_weighted_isometry U.2 _ _ (hDipoleInt₂ s ij).2).1⟩
  have hLeftZero (ij : ι × ι) :
      (∑ s : Spins S.card, ∫ x, (f s ij x).re • D₁ x) = 0 ∧
      (∑ s : Spins S.card, ∫ x, (f s ij x).im • D₁ x) = 0 := by
    constructor
    · exact (sum_integral_weighted_isometry U.1 _ (fun s x => (f s ij x).re)
        (fun s => (hDipoleInt₁ s ij).1)).trans (by rw [(hDipoleZero₁ ij).1, map_zero])
    · exact (sum_integral_weighted_isometry U.1 _ (fun s x => (f s ij x).im)
        (fun s => (hDipoleInt₁ s ij).2)).trans (by rw [(hDipoleZero₁ ij).2, map_zero])
  have hRightZero (ij : ι × ι) :
      (∑ s : Spins (n - S.card), ∫ y, (g s ij y).re • D₂ y) = 0 ∧
      (∑ s : Spins (n - S.card), ∫ y, (g s ij y).im • D₂ y) = 0 := by
    constructor
    · exact (sum_integral_weighted_isometry U.2 _ (fun s y => (g s ij y).re)
        (fun s => (hDipoleInt₂ s ij).1)).trans (by rw [(hDipoleZero₂ ij).1, map_zero])
    · exact (sum_integral_weighted_isometry U.2 _ (fun s y => (g s ij y).im)
        (fun s => (hDipoleInt₂ s ij).2)).trans (by rw [(hDipoleZero₂ ij).2, map_zero])
  have hMixed (A : X → Spatial) (B : Y → Spatial)
      (hA : ∀ s ij, Integrable (fun x => (f s ij x).re • A x) ∧
        Integrable (fun x => (f s ij x).im • A x))
      (hB : ∀ s ij, Integrable (fun y => (g s ij y).re • B y) ∧
        Integrable (fun y => (g s ij y).im • B y)) :
      (∀ s, Integrable (fun p : X × Y => ⟪A p.1, B p.2⟫_ℝ * (W s p).re)) ∧
      (∑ s, ∫ p : X × Y, ⟪A p.1, B p.2⟫_ℝ * (W s p).re) =
        ∑ ij : ι × ι,
          (⟪∑ s, ∫ x, (f s ij x).re • A x, ∑ t, ∫ y, (g t ij y).re • B y⟫_ℝ -
            ⟪∑ s, ∫ x, (f s ij x).im • A x, ∑ t, ∫ y, (g t ij y).im • B y⟫_ℝ) := by
    have hInt (s : Spins S.card × Spins (n - S.card)) (ij : ι × ι) :
        Integrable (fun p : X × Y => ⟪A p.1, B p.2⟫_ℝ *
          (f s.1 ij p.1 * g s.2 ij p.2).re) := by
      rw [Measure.volume_eq_prod]
      exact integrable_bilinear_mul_re_prod (innerSL ℝ) A B (f s.1 ij) (g s.2 ij)
        (hA s.1 ij).1 (hA s.1 ij).2 (hB s.2 ij).1 (hB s.2 ij).2
    have hRe (s : Spins n) (p : X × Y) : (W s p).re =
        ∑ ij : ι × ι, (f (spin s).1 ij p.1 * g (spin s).2 ij p.2).re := by
      rw [hF, Complex.re_sum]
    constructor
    · intro s
      simp_rw [hRe, Finset.mul_sum]
      exact integrable_finset_sum _ fun ij _ => hInt (spin s) ij
    · simp_rw [hRe, Finset.mul_sum]
      simp_rw [integral_finset_sum _ fun ij _ => hInt _ ij]
      rw [← spin.symm.sum_comp, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ij _
      simp only [spin.apply_symm_apply, Measure.volume_eq_prod]
      exact sum_spin_integral_weightedInner A B (fun s => f s ij) (fun t => g t ij)
        (fun s => hA s ij) (fun t => hB t ij)
  obtain ⟨hDCInt, hDC⟩ := hMixed D₁ C₂ hLeft hCubicInt₂
  obtain ⟨hCDInt, hCD⟩ := hMixed C₁ D₂ hCubicInt₁ hRight
  have hDCZero : (∑ s, ∫ p : X × Y, ⟪D₁ p.1, C₂ p.2⟫_ℝ * (W s p).re) = 0 := by
    simp only [hDC, (hLeftZero _).1, (hLeftZero _).2, inner_zero_left, sub_self, Finset.sum_const_zero]
  have hCDZero : (∑ s, ∫ p : X × Y, ⟪C₁ p.1, D₂ p.2⟫_ℝ * (W s p).re) = 0 := by
    simp only [hCD, (hRightZero _).1, (hRightZero _).2, inner_zero_right, sub_self, Finset.sum_const_zero]
  have hComplex (s : Spins n) (p : X × Y) :
      (((K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p)) *
        bodyFrameProductSumValue S u v z' s p).re = K p * (W s p).re := by
    rw [mul_assoc]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, W]
  have hJInt (s : Spins n) : Integrable (fun p : X × Y => J p * (W s p).re) := by
    have hKInt : Integrable (fun p : X × Y => K p * (W s p).re) := by
      simpa only [K, ← hComplex] using (hFull s).re
    apply (hKInt.sub ((hDCInt s).add (hCDInt s))).congr
    exact Filter.Eventually.of_forall fun p => by
      change K p * (W s p).re -
        (⟪D₁ p.1, C₂ p.2⟫_ℝ * (W s p).re + ⟪C₁ p.1, D₂ p.2⟫_ℝ * (W s p).re) = _
      rw [hK p]
      ring
  have hPerSpin (s : Spins n) :
      (∫ p : X × Y, (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) *
        bodyFrameProductSumValue S u v z' s p).re =
      ((∫ p : X × Y, ⟪D₁ p.1, C₂ p.2⟫_ℝ * (W s p).re) +
        (∫ p : X × Y, ⟪C₁ p.1, D₂ p.2⟫_ℝ * (W s p).re)) +
        ∫ p : X × Y, J p * (W s p).re := by
    have hi : Integrable (fun p : X × Y => (K p : ℂ) *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p) := hFull s
    have hReIntegral :
        (∫ p : X × Y, ((K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) *
          bodyFrameProductSumValue S u v z' s p).re) =
        (∫ p : X × Y, (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) *
          bodyFrameProductSumValue S u v z' s p).re := Complex.reCLM.integral_comp_comm hi
    rw [← hReIntegral]
    change (∫ p : X × Y, ((K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) *
      bodyFrameProductSumValue S u v z' s p).re) = _
    simp only [hComplex]
    simp only [hK, add_mul]
    have hOuter := integral_add ((hDCInt s).add (hCDInt s)) (hJInt s)
    have hInner := integral_add (hDCInt s) (hCDInt s)
    simpa only [Pi.add_apply, hInner] using hOuter
  rw [bodyFrameMultipoleMatrixCoefficient_rotate, Complex.re_sum]
  change (∑ s : Spins n, (∫ p : X × Y, (K p : ℂ) *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re) =
      ∑ s : Spins n, ∫ p : X × Y, J p * (W s p).re
  simp only [hPerSpin]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDCZero, hCDZero, zero_add, zero_add]

end Isomerization
