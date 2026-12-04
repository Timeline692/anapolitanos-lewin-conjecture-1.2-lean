import Isomerization.CapCoulombNullFactor
import Isomerization.GroundQuarticAngular
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

/-- Termwise integration of the null-cone factorization on a product measure.
The charge positions may vary on arbitrary measurable fragment spaces. -/
theorem integral_weighted_chargeCoulombDirection_of_complexNullCone
    {a b X Y : Type*} [Fintype a] [Fintype b] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (q : a → ℝ) (r : b → ℝ) (x : X → a → Spatial) (y : Y → b → Spatial)
    (f : X → ℂ) (g : Y → ℂ) (k : Fin 6) (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone)
    (hf : ∀ d, Integrable (fun p => f p * complexCoulombChargeMoment z q (x p) d) μ)
    (hg : ∀ d, Integrable (fun p => g p * complexCoulombChargeMoment z r (y p) d) ν) :
    let K (p : X × Y) := (chargeCoulombDirectionPolynomial q r (x p.1) (y p.2) k).eval z
    let L (d : ℕ) (s : X) := f s * complexCoulombChargeMoment z q (x s) d
    let R (d : ℕ) (s : Y) := g s * complexCoulombChargeMoment z r (y s) d
    Integrable (fun p => K p * (f p.1 * g p.2)) (μ.prod ν) ∧
      (∫ p, K p * (f p.1 * g p.2) ∂μ.prod ν) =
        coulombNullConeFactor k * ∑ d ∈ Finset.range (k.val + 1),
          ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) * (∫ s, L d s ∂μ) * (∫ s, R (k.val - d) s ∂ν) := by
  intro K L R
  let c (d : ℕ) : ℂ := (-1 : ℂ) ^ d * (k.val.choose d : ℂ)
  let term (d : ℕ) (p : X × Y) := c d * (L d p.1 * R (k.val - d) p.2)
  have hTerm (d : ℕ) : Integrable (term d) (μ.prod ν) :=
    ((hf d).mul_prod (hg (k.val - d))).const_mul (c d)
  have hEq (p : X × Y) :
      K p * (f p.1 * g p.2) = coulombNullConeFactor k * ∑ d ∈ Finset.range (k.val + 1), term d p := by
    change (chargeCoulombDirectionPolynomial q r (x p.1) (y p.2) k).eval z * _ = _
    rw [eval_chargeCoulombDirectionPolynomial_of_complexNullCone _ _ _ _ _ _ hz, mul_assoc, Finset.sum_mul]
    apply congrArg (coulombNullConeFactor k * ·)
    exact Finset.sum_congr rfl fun d _ => by dsimp [term, L, R, c]; ring
  refine ⟨((integrable_finset_sum _ fun d _ => hTerm d).const_mul _).congr
    (ae_of_all _ fun p => (hEq p).symm), ?_⟩
  calc
    _ = ∫ p, coulombNullConeFactor k * ∑ d ∈ Finset.range (k.val + 1), term d p ∂μ.prod ν :=
      integral_congr_ae (ae_of_all _ hEq)
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ fun d _ => hTerm d]
      apply congrArg (coulombNullConeFactor k * ·)
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [term, c]
      simp only [integral_const_mul, integral_prod_mul, mul_assoc]

/-- The quartic integral keeps the dipole–cubic and quadrupole–quadrupole
terms with their physical factors, for neutral fragments. -/
theorem integral_weighted_neutral_chargeCoulombDirection_four_of_complexNullCone
    {a b X Y : Type*} [Fintype a] [Fintype b] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (q : a → ℝ) (r : b → ℝ) (x : X → a → Spatial) (y : Y → b → Spatial)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (f : X → ℂ) (g : Y → ℂ) (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone)
    (hf : ∀ d, Integrable (fun p => f p * complexCoulombChargeMoment z q (x p) d) μ)
    (hg : ∀ d, Integrable (fun p => g p * complexCoulombChargeMoment z r (y p) d) ν) :
    let L (d : ℕ) := ∫ p, f p * complexCoulombChargeMoment z q (x p) d ∂μ
    let R (d : ℕ) := ∫ p, g p * complexCoulombChargeMoment z r (y p) d ∂ν
    (∫ p : X × Y, (chargeCoulombDirectionPolynomial q r (x p.1) (y p.2) 4).eval z *
      (f p.1 * g p.2) ∂μ.prod ν) =
      (105 / 4) * L 2 * R 2 - (35 / 2) * (L 1 * R 3 + L 3 * R 1) := by
  intro L R
  have hL₀ : L 0 = 0 := by
    have h (p : X) : complexCoulombChargeMoment z q (x p) 0 = 0 := by
      simp only [complexCoulombChargeMoment, pow_zero, mul_one]
      exact_mod_cast hq
    simp only [L, h, mul_zero, integral_zero]
  have hR₀ : R 0 = 0 := by
    have h (p : Y) : complexCoulombChargeMoment z r (y p) 0 = 0 := by
      simp only [complexCoulombChargeMoment, pow_zero, mul_one]
      exact_mod_cast hr
    simp only [R, h, mul_zero, integral_zero]
  have h := (integral_weighted_chargeCoulombDirection_of_complexNullCone
    μ ν q r x y f g 4 z hz hf hg).2
  change _ = coulombNullConeFactor 4 * ∑ d ∈ Finset.range 5,
    ((-1 : ℂ) ^ d * (Nat.choose 4 d : ℂ)) * L d * R (4 - d) at h
  rw [h, show coulombNullConeFactor 4 = 35 / 8 from rfl]
  norm_num [Finset.sum_range_succ, Nat.choose, hL₀, hR₀]
  ring

/-- The complex axial charge moment in the coordinates of one rotated fragment. -/
def bodyFrameComplexAxialChargeMoment (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (z : Fin 3 → ℂ) (d : ℕ) {k : ℕ} (p : Positions k) : ℂ :=
  complexCoulombChargeMoment z (fragmentPointCharge m ν side)
    (fun i => U (bodyFrameChargePosition m ν side Z p i)) d

private theorem continuous_and_polynomialGrowth_bodyFrameComplexAxialChargeMoment
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (z : Fin 3 → ℂ) (d k : ℕ) :
    let K := bodyFrameComplexAxialChargeMoment m ν side Z U z d (k := k)
    Continuous K ∧ ∃ C ≥ 0, ∀ p, ‖K p‖ ≤ C * (1 + ‖p‖) ^ d := by
  intro K
  let C := ∑ i, ‖z i‖
  let B := 1 + ∑ i, ‖Z.val i‖
  let q : FragmentChargeIndex m ν side k → ℝ := fragmentPointCharge m ν side
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBsum : (0 : ℝ) ≤ ∑ i, ‖Z.val i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := add_nonneg zero_le_one hBsum
  have hAx : Continuous (complexCoulombAxial z) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
  have hPos (i : FragmentChargeIndex m ν side k) :
      Continuous (fun p : Positions k => bodyFrameChargePosition m ν side Z p i) := by
    cases i
    · exact continuous_const
    · exact continuous_apply _
  have hAxBound (w : Spatial) : ‖complexCoulombAxial z w‖ ≤ C * ‖w‖ := by
    calc
      _ ≤ ∑ i, ‖z i * (w i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖z i‖ * ‖w‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (norm_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]
  have hPosBound (p : Positions k) (i : FragmentChargeIndex m ν side k) :
      ‖bodyFrameChargePosition m ν side Z p i‖ ≤ B * (1 + ‖p‖) := by
    cases i with
    | inl i =>
      change ‖Z.val i‖ ≤ _
      have h := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ i)
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
    | inr i =>
      change ‖p i‖ ≤ _
      have h := norm_le_pi_norm p i
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
  have hCont : Continuous K := by
    change Continuous (fun p : Positions k => ∑ i,
      (q i : ℂ) * complexCoulombAxial z (U (bodyFrameChargePosition m ν side Z p i)) ^ d)
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      ((hAx.comp (U.continuous.comp (hPos i))).pow d)
  refine ⟨hCont, (∑ i, ‖q i‖) * (C * B) ^ d, by positivity, fun p => ?_⟩
  calc
    ‖K p‖ ≤ ∑ i, ‖(q i : ℂ) * complexCoulombAxial z (U (bodyFrameChargePosition m ν side Z p i)) ^ d‖ := by
      change ‖∑ i, (q i : ℂ) * complexCoulombAxial z (U (bodyFrameChargePosition m ν side Z p i)) ^ d‖ ≤ _
      exact norm_sum_le _ _
    _ ≤ ∑ i, ‖q i‖ * (C * B * (1 + ‖p‖)) ^ d := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, norm_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (norm_nonneg _)
      rw [mul_assoc]
      refine (hAxBound _).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [U.norm_map]
      exact hPosBound p i
    _ = _ := by rw [← Finset.sum_mul, mul_pow, mul_assoc]

/-- Mixed exact ground-spinor weights integrate every polynomial axial charge moment. -/
theorem integrable_ground_bodyFrameComplexAxialChargeMoment
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u v : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k u)
    (hv : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k v)
    (s : Spins k) (b c : ℂ) (z : Fin 3 → ℂ) (d : ℕ) :
    Integrable (fun p => (conj (b * u.val (s, none) p) * (c * v.val (s, none) p)) *
      bodyFrameComplexAxialChargeMoment m ν side Z U z d p) := by
  let K := bodyFrameComplexAxialChargeMoment m ν side Z U z d (k := k)
  let W (p : Positions k) := conj (b * u.val (s, none) p) * (c * v.val (s, none) p)
  obtain ⟨hK, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameComplexAxialChargeMoment
    m ν side Z U z d k
  obtain ⟨hRe, hIm⟩ := integrable_ground_weighted_multipole _ Z hk hkN u v hu hv s b c K hK hC d hGrowth
  refine (hRe.add (hIm.const_mul Complex.I)).congr (ae_of_all _ fun p => ?_)
  change ((W p).re • K p) + Complex.I * ((W p).im • K p) = W p * K p
  simp only [Complex.real_smul]
  calc
    _ = (↑(W p).re + ↑(W p).im * Complex.I) * K p := by ring
    _ = _ := by rw [Complex.re_add_im]

/-- Evaluate the complex direction kernel before integrating the body-frame matrix element. -/
def bodyFrameComplexCoulombCoefficient {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Fin 3 → ℂ) (k : Fin 6) : ℂ :=
  ∑ s : Spins n, ∫ p : Positions S.card × Positions (n - S.card),
    (chargeCoulombDirectionPolynomial (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
      (fun i => U₁ (bodyFrameChargePosition m ν false Z₁ p.1 i))
      (fun j => U₂ (bodyFrameChargePosition m ν true Z₂ p.2 j)) k).eval e *
      conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p

/-- For real unit directions the integrated evaluation is the exact rotated body-frame coefficient. -/
theorem bodyFrameComplexCoulombCoefficient_of_unit {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' (fun i => (e i : ℂ)) k =
      bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun i => rotateClosedForm S.card U₁ (u i))
        (fun i => rotateClosedForm (n - S.card) U₂ (v i)) z z' e k := by
  rw [bodyFrameMultipoleMatrixCoefficient_rotate]
  unfold bodyFrameComplexCoulombCoefficient
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [eval_chargeCoulombDirectionPolynomial_of_unit _ _ _ _ e he k]
  rfl

set_option maxHeartbeats 2500000 in
/-- The actual neutral rank-four ground coefficient on the complex null cone
is the integrated sum of the (1,3), (2,2) and (3,1) fragment moments. -/
theorem bodyFrameComplexCoulombCoefficient_four_of_ground_complexNullCone
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let L (s : Spins n) (ij : ι × ι) (d : ℕ) :=
      ∫ p, bodyFrameProductWeightLeft S u z z' s ij p * bodyFrameComplexAxialChargeMoment m ν false Z₁ U₁ e d p
    let R (s : Spins n) (ij : ι × ι) (d : ℕ) :=
      ∫ p, bodyFrameProductWeightRight S v s ij p * bodyFrameComplexAxialChargeMoment m ν true Z₂ U₂ e d p
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' e 4 =
      ∑ s : Spins n, ∑ ij : ι × ι, ((105 / 4) * L s ij 2 * R s ij 2 - (35 / 2) *
        (L s ij 1 * R s ij 3 + L s ij 3 * R s ij 1)) := by
  intro L R
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let q : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let r : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let x (p : X) i := U₁ (bodyFrameChargePosition m ν false Z₁ p i)
  let y (p : Y) j := U₂ (bodyFrameChargePosition m ν true Z₂ p j)
  let f := bodyFrameProductWeightLeft S u z z'
  let g := bodyFrameProductWeightRight S v
  have hq : ∑ i, q i = 0 := by dsimp only [q]; rw [fragmentPointCharge_sum, hNeutral₁, sub_self]
  have hr : ∑ j, r j = 0 := by dsimp only [r]; rw [fragmentPointCharge_sum, hNeutral₂, sub_self]
  have hf (s : Spins n) (ij : ι × ι) (d : ℕ) :
      Integrable (fun p : X => f s ij p * complexCoulombChargeMoment e q (x p) d) volume :=
    integrable_ground_bodyFrameComplexAxialChargeMoment m ν false Z₁ U₁ h₁ hNeutral₁.le
      (u ij.1) (u ij.2) (hu ij.1) (hu ij.2) (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2) e d
  have hg (s : Spins n) (ij : ι × ι) (d : ℕ) :
      Integrable (fun p : Y => g s ij p * complexCoulombChargeMoment e r (y p) d) volume := by
    simpa only [g, bodyFrameProductWeightRight, one_mul] using
      integrable_ground_bodyFrameComplexAxialChargeMoment m ν true Z₂ U₂ h₂ hNeutral₂.le
        (v ij.1) (v ij.2) (hv ij.1) (hv ij.2) (electronicClusterSpinSplit S s).2 1 1 e d
  let K (p : X × Y) := (chargeCoulombDirectionPolynomial q r (x p.1) (y p.2) 4).eval e
  unfold bodyFrameComplexCoulombCoefficient
  apply Finset.sum_congr rfl
  intro s _
  change (∫ p : X × Y, K p * conj (bodyFrameProductSumValue S u v z s p) *
    bodyFrameProductSumValue S u v z' s p) = _
  have hEq (p : X × Y) : K p * conj (bodyFrameProductSumValue S u v z s p) *
      bodyFrameProductSumValue S u v z' s p = ∑ ij, K p * (f s ij p.1 * g s ij p.2) := by
    rw [mul_assoc, bodyFrameProductSum_cross_eq_sum_weights, Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ hEq), Measure.volume_eq_prod]
  have hInt (ij : ι × ι) : Integrable (fun p : X × Y => K p * (f s ij p.1 * g s ij p.2))
      ((volume : Measure X).prod (volume : Measure Y)) :=
    (integral_weighted_chargeCoulombDirection_of_complexNullCone volume volume q r x y
      (f s ij) (g s ij) 4 e he (hf s ij) (hg s ij)).1
  rw [integral_finset_sum _ fun ij _ => hInt ij]
  refine Finset.sum_congr rfl fun ij _ => ?_
  exact integral_weighted_neutral_chargeCoulombDirection_four_of_complexNullCone volume volume q r x y
    hq hr (f s ij) (g s ij) e he (hf s ij) (hg s ij)

private def bodyFrameComplexAxialSpinMatrixEntry
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (e : Fin 3 → ℂ) (d : ℕ) {k : ℕ} (u v : sobolevGraphClosure k) (s : Spins k) : ℂ :=
  ∫ p, (conj (u.val (s, none) p) * v.val (s, none) p) *
    bodyFrameComplexAxialChargeMoment m ν side Z U e d p

/-- The actual compressed axial charge moment of one fragment, including its spin sum. -/
def bodyFrameComplexAxialGroundMatrix {k : ℕ} {ι : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (e : Fin 3 → ℂ) (d : ℕ) (u : ι → sobolevGraphClosure k) : Matrix ι ι ℂ :=
  fun i j => ∑ s : Spins k, bodyFrameComplexAxialSpinMatrixEntry m ν side Z U e d (u i) (u j) s

private theorem sum_bodyFrameComplexAxial_weighted_product
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Fin 3 → ℂ) (ij : ι × ι) (d₁ d₂ : ℕ) :
    let L (s : Spins n) := ∫ p, bodyFrameProductWeightLeft S u z z' s ij p *
      bodyFrameComplexAxialChargeMoment m ν false Z₁ U₁ e d₁ p
    let R (s : Spins n) := ∫ p, bodyFrameProductWeightRight S v s ij p *
      bodyFrameComplexAxialChargeMoment m ν true Z₂ U₂ e d₂ p
    (∑ s, L s * R s) = conj (z ij.1) *
      (bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d₁ u ij.1 ij.2) * z' ij.2 *
      (bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d₂ v ij.1 ij.2) := by
  intro L R
  let spin := electronicClusterSpinSplit S
  let A := bodyFrameComplexAxialSpinMatrixEntry m ν false Z₁ U₁ e d₁ (u ij.1) (u ij.2)
  let B := bodyFrameComplexAxialSpinMatrixEntry m ν true Z₂ U₂ e d₂ (v ij.1) (v ij.2)
  have hLeft (s : Spins n) : L s = conj (z ij.1) * A (spin s).1 * z' ij.2 := by
    change (∫ p, bodyFrameProductWeightLeft S u z z' s ij p *
      bodyFrameComplexAxialChargeMoment m ν false Z₁ U₁ e d₁ p) = _
    unfold A bodyFrameComplexAxialSpinMatrixEntry
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by simp only [bodyFrameProductWeightLeft, map_mul, spin]; ring
  have hRight (s : Spins n) : R s = B (spin s).2 := rfl
  simp only [hLeft, hRight]
  rw [← spin.symm.sum_comp]
  simp only [spin.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  change (∑ s : Spins S.card, ∑ t : Spins (n - S.card),
    conj (z ij.1) * A s * z' ij.2 * B t) =
    conj (z ij.1) * (∑ s, A s) * z' ij.2 * ∑ t, B t
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 2500000 in
/-- The quartic null-cone matrix element in terms of actual spin-summed
fragment compressions, for arbitrary ground product-basis superpositions. -/
theorem bodyFrameComplexCoulombCoefficient_four_of_ground_eq_axialMatrices
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d u
    let B (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d v
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' e 4 =
      ∑ ij : ι × ι, (conj (z ij.1) * ((105 / 4) * A 2 ij.1 ij.2 * B 2 ij.1 ij.2 -
        (35 / 2) * (A 1 ij.1 ij.2 * B 3 ij.1 ij.2 + A 3 ij.1 ij.2 * B 1 ij.1 ij.2)) * z' ij.2) := by
  intro A B
  rw [bodyFrameComplexCoulombCoefficient_four_of_ground_complexNullCone
    m ν Z₁ Z₂ S U₁ U₂ u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv]
  dsimp only
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_bodyFrameComplexAxial_weighted_product m ν Z₁ Z₂ S U₁ U₂ u v z z' e ij 2 2,
    sum_bodyFrameComplexAxial_weighted_product m ν Z₁ Z₂ S U₁ U₂ u v z z' e ij 1 3,
    sum_bodyFrameComplexAxial_weighted_product m ν Z₁ Z₂ S U₁ U₂ u v z z' e ij 3 1]
  change (105 / 4 : ℂ) * (conj (z ij.1) * A 2 ij.1 ij.2 * z' ij.2 * B 2 ij.1 ij.2) - _ = _
  ring


set_option maxHeartbeats 4200000 in
/-- The physical body-frame coefficient on the complex null cone, at
every retained degree, in terms of the two spin-summed axial matrices.
The two electronic families may be in any fixed rotated body frames. -/
theorem bodyFrameComplexCoulombCoefficient_of_ground_eq_axialMatrices
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d u
    let B (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d v
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' e k =
      coulombNullConeFactor k * ∑ d ∈ Finset.range (k.val + 1),
        ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) * ∑ ij : ι × ι,
          conj (z ij.1) * A d ij.1 ij.2 * z' ij.2 * B (k.val - d) ij.1 ij.2 := by
  intro A B
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let q : FragmentChargeIndex m ν false S.card → ℝ := fragmentPointCharge m ν false
  let r : FragmentChargeIndex m ν true (n - S.card) → ℝ := fragmentPointCharge m ν true
  let x (p : X) i := U₁ (bodyFrameChargePosition m ν false Z₁ p i)
  let y (p : Y) j := U₂ (bodyFrameChargePosition m ν true Z₂ p j)
  let f := bodyFrameProductWeightLeft S u z z'
  let g := bodyFrameProductWeightRight S v
  let K (p : X × Y) := (chargeCoulombDirectionPolynomial q r (x p.1) (y p.2) k).eval e
  let L (s : Spins n) (ij : ι × ι) (d : ℕ) :=
    ∫ p : X, f s ij p * complexCoulombChargeMoment e q (x p) d
  let R (s : Spins n) (ij : ι × ι) (d : ℕ) :=
    ∫ p : Y, g s ij p * complexCoulombChargeMoment e r (y p) d
  let c (d : ℕ) : ℂ := (-1 : ℂ) ^ d * (k.val.choose d : ℂ)
  have hf (s : Spins n) (ij : ι × ι) (d : ℕ) :
      Integrable (fun p : X => f s ij p * complexCoulombChargeMoment e q (x p) d) :=
    integrable_ground_bodyFrameComplexAxialChargeMoment m ν false Z₁ U₁ h₁ hNe₁
      (u ij.1) (u ij.2) (hu ij.1) (hu ij.2) (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2) e d
  have hg (s : Spins n) (ij : ι × ι) (d : ℕ) :
      Integrable (fun p : Y => g s ij p * complexCoulombChargeMoment e r (y p) d) := by
    simpa only [g, bodyFrameProductWeightRight, one_mul] using
      integrable_ground_bodyFrameComplexAxialChargeMoment m ν true Z₂ U₂ h₂ hNe₂
        (v ij.1) (v ij.2) (hv ij.1) (hv ij.2) (electronicClusterSpinSplit S s).2 1 1 e d
  have hSpin (s : Spins n) :
      (∫ p : X × Y, K p * conj (bodyFrameProductSumValue S u v z s p) *
        bodyFrameProductSumValue S u v z' s p) =
        coulombNullConeFactor k * ∑ ij : ι × ι, ∑ d ∈ Finset.range (k.val + 1),
          c d * (L s ij d * R s ij (k.val - d)) := by
    have hEq (p : X × Y) : K p * conj (bodyFrameProductSumValue S u v z s p) *
        bodyFrameProductSumValue S u v z' s p = ∑ ij, K p * (f s ij p.1 * g s ij p.2) := by
      rw [mul_assoc, bodyFrameProductSum_cross_eq_sum_weights, Finset.mul_sum]
    rw [integral_congr_ae (ae_of_all _ hEq), Measure.volume_eq_prod]
    have hInt (ij : ι × ι) := integral_weighted_chargeCoulombDirection_of_complexNullCone
      volume volume q r x y (f s ij) (g s ij) k e he (hf s ij) (hg s ij)
    rw [integral_finset_sum _ (fun ij _ => (hInt ij).1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simpa only [c, L, R, mul_assoc] using (hInt ij).2
  change (∑ s : Spins n, ∫ p : X × Y, K p * conj (bodyFrameProductSumValue S u v z s p) *
    bodyFrameProductSumValue S u v z' s p) = _
  simp_rw [hSpin]
  rw [← Finset.mul_sum, Finset.sum_comm_cycle]
  apply congrArg (coulombNullConeFactor k * ·)
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [← Finset.mul_sum]
  apply congrArg (c d * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  exact sum_bodyFrameComplexAxial_weighted_product m ν Z₁ Z₂ S U₁ U₂ u v z z' e ij d (k.val - d)

/-- The axial moment of a neutral fragment at degree zero vanishes
before and after compression to any electronic family. -/
theorem bodyFrameComplexAxialGroundMatrix_zero_of_neutral
    {k : ℕ} {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (e : Fin 3 → ℂ) (u : ι → sobolevGraphClosure k)
    (hNeutral : k = (nuclearFragment m ν side).electrons) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U e 0 u = 0 := by
  have hCharge : (∑ a : FragmentChargeIndex m ν side k, fragmentPointCharge m ν side a) = 0 := by
    rw [fragmentPointCharge_sum, hNeutral, sub_self]
  have hMoment (p : Positions k) : bodyFrameComplexAxialChargeMoment m ν side Z U e 0 p = 0 := by
    simp only [bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, pow_zero, mul_one]
    exact_mod_cast hCharge
  ext i j
  simp only [bodyFrameComplexAxialGroundMatrix, bodyFrameComplexAxialSpinMatrixEntry, hMoment,
    mul_zero, integral_zero, Finset.sum_const_zero, Matrix.zero_apply]

end Isomerization
