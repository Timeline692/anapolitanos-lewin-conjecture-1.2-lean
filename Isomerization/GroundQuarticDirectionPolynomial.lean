import Isomerization.GroundCoulombNullIntegration
import Mathlib.Algebra.BigOperators.Ring.Finset

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Kronecker

noncomputable section
namespace Isomerization

private def quarticCartesianDegree (r : Fin 3) : ℕ := ![4, 2, 0] r

private theorem quarticCartesianDegree_add (r : Fin 3) : quarticCartesianDegree r + 2 * r.val = 4 := by
  fin_cases r <;> decide

private abbrev QuarticCartesianTerm := Σ r : Fin 3, Fin (quarticCartesianDegree r) → Fin 3

private def quarticCartesianFactor (r : Fin 3) : ℂ := ![35 / 8, -30 / 8, 3 / 8] r

private def quarticDirectionSquare : MvPolynomial (Fin 3) ℂ := ∑ i : Fin 3, X i ^ 2

private def quarticCartesianDirectionTerm (t : QuarticCartesianTerm) : MvPolynomial (Fin 3) ℂ :=
  C (quarticCartesianFactor t.1) * ((∏ i, X (t.2 i)) * quarticDirectionSquare ^ t.1.val)

private def quarticCartesianDisplacementTerm (t : QuarticCartesianTerm) (w : Spatial) : ℂ :=
  (∏ i, (w (t.2 i) : ℂ)) * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ t.1.val

private theorem quarticCartesianDirectionTerm_homogeneous (t : QuarticCartesianTerm) :
    (quarticCartesianDirectionTerm t).IsHomogeneous 4 := by
  have hSquare : quarticDirectionSquare.IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2
  have hProd : (∏ i, (X (R := ℂ) (t.2 i))).IsHomogeneous (quarticCartesianDegree t.1) := by
    have h := IsHomogeneous.prod Finset.univ (fun i => X (R := ℂ) (t.2 i)) (fun _ => 1)
      (fun i _ => isHomogeneous_X ℂ (t.2 i))
    simpa using h
  have h := (hProd.mul (hSquare.pow t.1.val)).C_mul (quarticCartesianFactor t.1)
  rw [quarticCartesianDegree_add] at h
  exact h

private theorem quarticCartesianDisplacementTerm_continuous (t : QuarticCartesianTerm) :
    Continuous (quarticCartesianDisplacementTerm t) := by
  unfold quarticCartesianDisplacementTerm
  exact (continuous_finset_prod _ fun i _ => Complex.continuous_ofReal.comp
    (EuclideanSpace.proj (t.2 i)).continuous).mul ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).pow _)

private theorem quarticCartesianDisplacementTerm_norm_le (t : QuarticCartesianTerm) (w : Spatial) :
    ‖quarticCartesianDisplacementTerm t w‖ ≤ ‖w‖ ^ 4 := by
  unfold quarticCartesianDisplacementTerm
  rw [norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Complex.norm_real]
  calc
    _ ≤ (∏ _ : Fin (quarticCartesianDegree t.1), ‖w‖) * (‖w‖ ^ 2) ^ t.1.val :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => PiLp.norm_apply_le w (t.2 i))) (by positivity)
    _ = ‖w‖ ^ 4 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add, quarticCartesianDegree_add]

private theorem sum_quarticCartesianTerm_eval_at_rank (r : Fin 3) (z : Fin 3 → ℂ) (w : Spatial) :
    (∑ f : Fin (quarticCartesianDegree r) → Fin 3,
      (quarticCartesianDirectionTerm ⟨r, f⟩).eval z * quarticCartesianDisplacementTerm ⟨r, f⟩ w) =
      quarticCartesianFactor r * (complexCoulombAxial z w) ^ quarticCartesianDegree r *
        ((∑ i, z i ^ 2) * ((‖w‖ ^ 2 : ℝ) : ℂ)) ^ r.val := by
  have hSquare : quarticDirectionSquare.eval z = ∑ i, z i ^ 2 := by
    simp only [quarticDirectionSquare, map_sum, map_pow, eval_X]
  have hPow : (complexCoulombAxial z w) ^ quarticCartesianDegree r =
      ∑ f : Fin (quarticCartesianDegree r) → Fin 3, ∏ i, z (f i) * (w (f i) : ℂ) :=
    Fintype.sum_pow (fun i => z i * (w i : ℂ)) _
  simp only [quarticCartesianDirectionTerm, quarticCartesianDisplacementTerm, map_mul, eval_C,
    map_prod, eval_X, map_pow, hSquare, hPow, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, ← Finset.sum_mul, mul_pow]; ring

private theorem eval_coulombDirectionPolynomial_four_eq_cartesian (z : Fin 3 → ℂ) (w : Spatial) :
    (coulombDirectionPolynomial w 4).eval z =
      ∑ t : QuarticCartesianTerm,
        (quarticCartesianDirectionTerm t).eval z * quarticCartesianDisplacementTerm t w := by
  rw [Fintype.sum_sigma]
  simp_rw [sum_quarticCartesianTerm_eval_at_rank]
  rw [Fin.sum_univ_three]
  let A : MvPolynomial (Fin 3) ℂ := ∑ i, X i * C (w i : ℂ)
  let Q : MvPolynomial (Fin 3) ℂ := C ((‖w‖ ^ 2 : ℝ) : ℂ) * ∑ i : Fin 3, X i ^ 2
  change (C (35 / 8) * A ^ 4 + C (-30 / 8) * (A ^ 2 * Q) + C (3 / 8) * Q ^ 2).eval z = _
  simp [A, Q, complexCoulombAxial, quarticCartesianDegree, quarticCartesianFactor]
  ring

private theorem measurable_groundProductWeight {k : ℕ} (u v : sobolevGraphClosure k)
    (s : Spins k) (b c : ℂ) :
    Measurable (fun p => conj (b * u.val (s, none) p) * (c * v.val (s, none) p)) :=
  (continuous_star.measurable.comp (measurable_const.mul (Lp.stronglyMeasurable (u.val (s, none))).measurable)).mul
    (measurable_const.mul (Lp.stronglyMeasurable (v.val (s, none))).measurable)

private theorem integrable_groundProductWeight_norm_growth
    (m : Molecule) (Z : Configuration m) {k : ℕ} (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u v : sobolevGraphClosure k) (hu : IsClosedFragmentGroundMinimizer m Z k u)
    (hv : IsClosedFragmentGroundMinimizer m Z k v) (s : Spins k) (b c : ℂ) :
    Integrable (fun p => ‖conj (b * u.val (s, none) p) * (c * v.val (s, none) p)‖ * (1 + ‖p‖) ^ 4) := by
  let W (p : Positions k) := conj (b * u.val (s, none) p) * (c * v.val (s, none) p)
  let K : Positions k → ℂ := fun p => ((1 + ‖p‖) ^ 4 : ℝ)
  have hK : Continuous K := Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow 4)
  have hNorm (p : Positions k) : ‖K p‖ = (1 + ‖p‖) ^ 4 := by
    simp only [K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖p‖) ^ 4)]
  obtain ⟨hRe, hIm⟩ := integrable_ground_weighted_multipole m Z hk hkN u v hu hv s b c K hK
    zero_le_one 4 (fun p => by rw [hNorm, one_mul])
  have h : Integrable (fun p => W p * K p) := by
    refine (hRe.add (hIm.const_mul Complex.I)).congr (ae_of_all _ fun p => ?_)
    change ((W p).re • K p) + Complex.I * ((W p).im • K p) = W p * K p
    simp only [Complex.real_smul]
    calc
      _ = (↑(W p).re + ↑(W p).im * Complex.I) * K p := by ring
      _ = _ := by rw [Complex.re_add_im]
  simpa only [W, norm_mul, hNorm] using h.norm

private theorem bodyFrameCartesianCharge_continuous_and_growth
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (i : FragmentChargeIndex m ν side k) :
    let x (p : Positions k) := U (bodyFrameChargePosition m ν side Z p i)
    Continuous x ∧ ∀ p, ‖x p‖ ≤ (1 + ∑ j, ‖Z.val j‖) * (1 + ‖p‖) := by
  intro x
  refine ⟨U.continuous.comp ?_, fun p => ?_⟩
  · cases i
    · exact continuous_const
    · exact continuous_apply _
  · change ‖U (bodyFrameChargePosition m ν side Z p i)‖ ≤ _
    rw [U.norm_map]
    have hSum : (0 : ℝ) ≤ ∑ j, ‖Z.val j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    cases i with
    | inl i =>
      change ‖Z.val i‖ ≤ _
      have h := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ i)
      nlinarith [norm_nonneg p, mul_nonneg hSum (norm_nonneg p)]
    | inr i =>
      change ‖p i‖ ≤ _
      have h := norm_le_pi_norm p i
      nlinarith [norm_nonneg p, mul_nonneg hSum (norm_nonneg p)]

private def bodyFrameCartesianCrossKernel
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (t : QuarticCartesianTerm) {a b : ℕ}
    (p : Positions a × Positions b) : ℂ :=
  ∑ i : FragmentChargeIndex m ν false a, ∑ j : FragmentChargeIndex m ν true b,
    (((fragmentPointCharge m ν false i) * (fragmentPointCharge m ν true j) : ℝ) : ℂ) *
      quarticCartesianDisplacementTerm t (U₂ (bodyFrameChargePosition m ν true Z₂ p.2 j) -
        U₁ (bodyFrameChargePosition m ν false Z₁ p.1 i))

set_option maxHeartbeats 1800000 in
private theorem integrable_bodyFrameCartesianCross_productWeight
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (t : QuarticCartesianTerm) (s : Spins n)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    Integrable (fun p : Positions S.card × Positions (n - S.card) =>
      bodyFrameCartesianCrossKernel m ν Z₁ Z₂ U₁ U₂ t p *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p) := by
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let f := bodyFrameProductWeightLeft S u z z' s
  let g := bodyFrameProductWeightRight S v s
  let K := bodyFrameCartesianCrossKernel m ν Z₁ Z₂ U₁ U₂ t (a := S.card) (b := n - S.card)
  rw [Measure.volume_eq_prod]
  have hProduct (ij : ι × ι) : Integrable (fun p : X × Y => K p * (f ij p.1 * g ij p.2))
      ((volume : Measure X).prod (volume : Measure Y)) := by
    have hf : Integrable (fun p : X => ‖f ij p‖ * (1 + ‖p‖) ^ 4) :=
      integrable_groundProductWeight_norm_growth _ Z₁ h₁ hNe₁ _ _ (hu ij.1) (hu ij.2)
        (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2)
    have hg : Integrable (fun p : Y => ‖g ij p‖ * (1 + ‖p‖) ^ 4) := by
      simpa only [g, bodyFrameProductWeightRight, one_mul] using
        integrable_groundProductWeight_norm_growth _ Z₂ h₂ hNe₂ _ _ (hv ij.1) (hv ij.2)
          (electronicClusterSpinSplit S s).2 1 1
    have hf₀ : Measurable (f ij) := measurable_groundProductWeight _ _ _ _ _
    have hg₀ : Measurable (g ij) := by
      simpa only [g, bodyFrameProductWeightRight, one_mul] using
        measurable_groundProductWeight (v ij.1) (v ij.2) (electronicClusterSpinSplit S s).2 1 1
    simp only [K, bodyFrameCartesianCrossKernel, Finset.sum_mul]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    let x (p : X) := U₁ (bodyFrameChargePosition m ν false Z₁ p i)
    let y (p : Y) := U₂ (bodyFrameChargePosition m ν true Z₂ p j)
    let B₁ := 1 + ∑ i, ‖Z₁.val i‖
    let B₂ := 1 + ∑ j, ‖Z₂.val j‖
    obtain ⟨hx, hxBound⟩ := bodyFrameCartesianCharge_continuous_and_growth m ν false Z₁ U₁ i
    obtain ⟨hy, hyBound⟩ := bodyFrameCartesianCharge_continuous_and_growth m ν true Z₂ U₂ j
    have hK₀ : Continuous (fun p : X × Y => quarticCartesianDisplacementTerm t (y p.2 - x p.1)) :=
      (quarticCartesianDisplacementTerm_continuous t).comp ((hy.comp continuous_snd).sub (hx.comp continuous_fst))
    have hBound (p : X × Y) : ‖y p.2 - x p.1‖ ≤ (B₁ + B₂) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
      have hA : 1 ≤ 1 + ‖p.1‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hB : 1 ≤ 1 + ‖p.2‖ := le_add_of_nonneg_right (norm_nonneg _)
      have hX : 1 + ‖p.1‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := le_mul_of_one_le_right (by positivity) hB
      have hY : 1 + ‖p.2‖ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) := le_mul_of_one_le_left (by positivity) hA
      calc
        _ ≤ ‖y p.2‖ + ‖x p.1‖ := norm_sub_le _ _
        _ ≤ B₂ * (1 + ‖p.2‖) + B₁ * (1 + ‖p.1‖) := add_le_add (hyBound _) (hxBound _)
        _ ≤ B₂ * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) + B₁ * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) :=
          add_le_add (mul_le_mul_of_nonneg_left hY (by dsimp [B₂]; positivity))
            (mul_le_mul_of_nonneg_left hX (by dsimp [B₁]; positivity))
        _ = _ := by ring
    have hDom := (hf.mul_prod hg).const_mul ((B₁ + B₂) ^ 4)
    have hW : Integrable (fun p : X × Y => quarticCartesianDisplacementTerm t (y p.2 - x p.1) *
        (f ij p.1 * g ij p.2)) ((volume : Measure X).prod (volume : Measure Y)) := by
      apply hDom.mono' (hK₀.measurable.mul ((hf₀.comp measurable_fst).mul (hg₀.comp measurable_snd))).aestronglyMeasurable
      filter_upwards with p
      rw [norm_mul, norm_mul]
      calc
        _ ≤ ((B₁ + B₂) * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 4 * (‖f ij p.1‖ * ‖g ij p.2‖) :=
          mul_le_mul_of_nonneg_right ((quarticCartesianDisplacementTerm_norm_le t _).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hBound p) _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by rw [mul_pow, mul_pow]; ring
    simpa only [x, y, mul_assoc] using hW.const_mul
      (((fragmentPointCharge m ν false i) * (fragmentPointCharge m ν true j) : ℝ) : ℂ)
  refine (integrable_finset_sum (Finset.univ : Finset (ι × ι)) fun ij _ => hProduct ij).congr
    (ae_of_all _ fun p => ?_)
  change (∑ ij, K p * (f ij p.1 * g ij p.2)) = K p *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  rw [← Finset.mul_sum, mul_assoc, bodyFrameProductSum_cross_eq_sum_weights]

private theorem eval_chargeCoulombDirectionPolynomial_four_eq_cartesian
    {a b : Type*} [Fintype a] [Fintype b] (q : a → ℝ) (r : b → ℝ)
    (x : a → Spatial) (y : b → Spatial) (e : Fin 3 → ℂ) :
    (chargeCoulombDirectionPolynomial q r x y 4).eval e =
      ∑ t : QuarticCartesianTerm, (∑ i, ∑ j, ((q i * r j : ℝ) : ℂ) *
        quarticCartesianDisplacementTerm t (y j - x i)) * (quarticCartesianDirectionTerm t).eval e := calc
  _ = ∑ i, ∑ j, ∑ t : QuarticCartesianTerm, ((q i * r j : ℝ) : ℂ) *
      ((quarticCartesianDirectionTerm t).eval e * quarticCartesianDisplacementTerm t (y j - x i)) := by
    simp only [chargeCoulombDirectionPolynomial, map_sum, map_mul, eval_C,
      eval_coulombDirectionPolynomial_four_eq_cartesian, Finset.mul_sum]
  _ = ∑ t : QuarticCartesianTerm, ∑ i, ∑ j, ((q i * r j : ℝ) : ℂ) *
      ((quarticCartesianDirectionTerm t).eval e * quarticCartesianDisplacementTerm t (y j - x i)) :=
    Finset.sum_comm_cycle
  _ = _ := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The homogeneous quartic direction polynomial with coefficients integrated
against the exact, uncut ground product spinors. -/
def bodyFrameGroundQuarticDirectionPolynomial {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ t : QuarticCartesianTerm, C (∑ s : Spins n, ∫ p : Positions S.card × Positions (n - S.card),
    bodyFrameCartesianCrossKernel m ν Z₁ Z₂ U₁ U₂ t p *
      conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p) *
    quarticCartesianDirectionTerm t

theorem bodyFrameGroundQuarticDirectionPolynomial_isHomogeneous {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) :
    (bodyFrameGroundQuarticDirectionPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z').IsHomogeneous 4 :=
  IsHomogeneous.sum _ _ _ fun t _ => (quarticCartesianDirectionTerm_homogeneous t).C_mul _

set_option maxHeartbeats 2000000 in
/-- Evaluation of the integrated homogeneous polynomial commutes with the
actual, continuous electronic integrations. -/
theorem eval_bodyFrameGroundQuarticDirectionPolynomial {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Fin 3 → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    (bodyFrameGroundQuarticDirectionPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z').eval e =
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' e 4 := by
  simp only [bodyFrameGroundQuarticDirectionPolynomial, bodyFrameComplexCoulombCoefficient,
    map_sum, map_mul, eval_C, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let X := Positions S.card × Positions (n - S.card)
  let F (t : QuarticCartesianTerm) (p : X) := bodyFrameCartesianCrossKernel m ν Z₁ Z₂ U₁ U₂ t p *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have hInt (t : QuarticCartesianTerm) : Integrable (fun p => F t p * (quarticCartesianDirectionTerm t).eval e) :=
    (integrable_bodyFrameCartesianCross_productWeight m ν Z₁ Z₂ S U₁ U₂ u v z z' t s
      h₁ h₂ hNe₁ hNe₂ hu hv).mul_const _
  simp_rw [← integral_mul_const]
  rw [← integral_finset_sum _ fun t _ => hInt t]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [eval_chargeCoulombDirectionPolynomial_four_eq_cartesian, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by dsimp only [F, bodyFrameCartesianCrossKernel]; ring

/-- The actual degree-four Coulomb direction operator on the product ground basis. -/
def bodyFrameGroundQuarticDirectionMatrix {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card)) :
    Matrix (a × b) (a × b) (MvPolynomial (Fin 3) ℂ) :=
  fun i j => bodyFrameGroundQuarticDirectionPolynomial m ν Z₁ Z₂ S U₁ U₂
    (fun k : a × b => u k.1) (fun k : a × b => v k.2) (Pi.single i 1) (Pi.single j 1)

theorem bodyFrameGroundQuarticDirectionMatrix_isHomogeneous
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card)) (i j : a × b) :
    (bodyFrameGroundQuarticDirectionMatrix m ν Z₁ Z₂ S U₁ U₂ u v i j).IsHomogeneous 4 :=
  bodyFrameGroundQuarticDirectionPolynomial_isHomogeneous m ν Z₁ Z₂ S U₁ U₂ _ _ _ _

/-- Evaluating the quartic polynomial matrix on a real unit direction gives
the exact physical coefficient on every pair of product ground basis vectors. -/
theorem eval_bodyFrameGroundQuarticDirectionMatrix_of_unit
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) (i j : a × b) :
    (bodyFrameGroundQuarticDirectionMatrix m ν Z₁ Z₂ S U₁ U₂ u v i j).eval (fun k => (e k : ℂ)) =
      bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun k : a × b => rotateClosedForm S.card U₁ (u k.1))
        (fun k : a × b => rotateClosedForm (n - S.card) U₂ (v k.2)) (Pi.single i 1) (Pi.single j 1) e 4 :=
  (eval_bodyFrameGroundQuarticDirectionPolynomial m ν Z₁ Z₂ S U₁ U₂ _ _ _ _ _
    h₁ h₂ hNe₁ hNe₂ (fun k : a × b => hu k.1) (fun k : a × b => hv k.2)).trans
      (bodyFrameComplexCoulombCoefficient_of_unit m ν Z₁ Z₂ S U₁ U₂ _ _ _ _ e he 4)

private theorem sum_conj_single_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (i j : ι) :
    (∑ pq : ι × ι, conj ((Pi.single i (1 : ℂ) : ι → ℂ) pq.1) * K pq.1 pq.2 *
      (Pi.single j (1 : ℂ) : ι → ℂ) pq.2) = K i j := by
  rw [Fintype.sum_prod_type]
  simp [Pi.single_apply, apply_ite (starRingEnd ℂ), ite_mul, mul_ite]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
/-- On the complex null cone the actual continuous quartic matrix has precisely
the dipole–cubic and quadrupole–quadrupole Kronecker contributions. -/
theorem eval_bodyFrameGroundQuarticDirectionMatrix_of_complexNullCone
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d u
    let B (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d v
    (bodyFrameGroundQuarticDirectionMatrix m ν Z₁ Z₂ S U₁ U₂ u v).map (eval e) =
      (105 / 4 : ℂ) • (A 2 ⊗ₖ B 2) - (35 / 2 : ℂ) • (A 1 ⊗ₖ B 3 + A 3 ⊗ₖ B 1) := by
  intro A B
  let K := (105 / 4 : ℂ) • (A 2 ⊗ₖ B 2) - (35 / 2 : ℂ) • (A 1 ⊗ₖ B 3 + A 3 ⊗ₖ B 1)
  refine Matrix.ext fun i j => ?_
  let U (p : a × b) := u p.1
  let V (p : a × b) := v p.2
  calc
    _ = bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ U V (Pi.single i 1) (Pi.single j 1) e 4 :=
      eval_bodyFrameGroundQuarticDirectionPolynomial m ν Z₁ Z₂ S U₁ U₂ U V _ _ e
        h₁ h₂ hNeutral₁.le hNeutral₂.le (fun p => hu p.1) (fun p => hv p.2)
    _ = ∑ pq : (a × b) × (a × b), conj ((Pi.single i (1 : ℂ) : (a × b) → ℂ) pq.1) * K pq.1 pq.2 *
      (Pi.single j (1 : ℂ) : (a × b) → ℂ) pq.2 := by
      rw [bodyFrameComplexCoulombCoefficient_four_of_ground_eq_axialMatrices
        m ν Z₁ Z₂ S U₁ U₂ U V _ _ e he h₁ h₂ hNeutral₁ hNeutral₂ (fun p => hu p.1) (fun p => hv p.2)]
      simp only [K, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul, mul_assoc]
      rfl
    _ = _ := sum_conj_single_mul_single K i j

end Isomerization
