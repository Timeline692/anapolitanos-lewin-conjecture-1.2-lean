import Mathlib.Algebra.MvPolynomial.Funext
import Isomerization.ExteriorCoulombMultipoleHarmonic
import Isomerization.GroundCoulombNullIntegration
import Mathlib.Algebra.BigOperators.Ring.Finset

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

private theorem trace_integrated_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Spatial → ℝ) (x : Spatial) (hf : ∀ i, ContDiffAt ℝ 2 (f i) x) :
    (spatialHessianMatrix (fun y => ∑ i ∈ s, f i y) x).trace =
      ∑ i ∈ s, (spatialHessianMatrix (f i) x).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [spatialHessianMatrix, Matrix.trace]
  | insert i s hi ih =>
    have hSmooth : ContDiffAt ℝ 2 (fun y => ∑ j ∈ s, f j y) x := ContDiffAt.sum (fun j _ => hf j)
    simp only [Finset.sum_insert hi]
    rw [trace_spatialHessianMatrix_add (hf i) hSmooth, ih]

private theorem trace_integrated_separated {ι : Type*} [Fintype ι]
    (f : ι → Spatial → ℝ) (b : ι → ℝ) (x : Spatial) (hf : ∀ i, ContDiff ℝ 2 (f i)) :
    (spatialHessianMatrix (fun y => ∑ i, b i * f i y) x).trace =
      ∑ i, b i * (spatialHessianMatrix (f i) x).trace := by
  rw [trace_integrated_finset_sum Finset.univ (fun i y => b i * f i y) x
    (fun i => (contDiff_const.mul (hf i)).contDiffAt)]
  exact Finset.sum_congr rfl fun i _ => trace_spatialHessianMatrix_const_mul (hf i).contDiffAt _

/-- A finite angular expansion permits exact interchange of the spatial
Hessian trace with integration of its scalar coefficients. -/
theorem trace_hessian_integral_separated {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (f : ι → Spatial → ℝ) (b : ι → X → ℝ)
    (hf : ∀ i, ContDiff ℝ 2 (f i)) (hb : ∀ i, Integrable (b i) μ) (x : Spatial) :
    (spatialHessianMatrix (fun y => ∫ p, ∑ i, b i p * f i y ∂μ) x).trace =
      ∫ p, (spatialHessianMatrix (fun y => ∑ i, b i p * f i y) x).trace ∂μ := by
  have hEval (y : Spatial) : (∫ p, ∑ i, b i p * f i y ∂μ) =
      ∑ i, (∫ p, b i p ∂μ) * f i y := by
    rw [integral_finset_sum _ fun i _ => (hb i).mul_const (f i y)]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  rw [funext hEval, trace_integrated_separated f _ x hf]
  simp_rw [trace_integrated_separated f _ x hf]
  rw [integral_finset_sum _ fun i _ => (hb i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => (integral_mul_const _ _).symm

private def legendrePower (k : Fin 6) (j : Fin 3) : ℕ := k.val - 2 * j.val

private abbrev CoulombCartesianTerm (k : Fin 6) := Σ j : Fin 3, Fin (legendrePower k j) → Fin 3

private def legendreCoefficient (k : Fin 6) (j : Fin 3) : ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![3 / 2, -1 / 2, 0], ![-5 / 2, 3 / 2, 0],
    ![35 / 8, -30 / 8, 3 / 8], ![-63 / 8, 70 / 8, -15 / 8]] k j

private def coulombDirectionSquare : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, X i ^ 2

private def coulombAngularPolynomial {k : Fin 6} (t : CoulombCartesianTerm k) :
    MvPolynomial (Fin 3) ℝ :=
  C (legendreCoefficient k t.1) * ((∏ i, X (t.2 i)) * coulombDirectionSquare ^ t.1.val)

private def coulombAngularTerm {k : Fin 6} (t : CoulombCartesianTerm k) (x : Spatial) : ℝ :=
  legendreCoefficient k t.1 * ((∏ i, x (t.2 i)) * (‖x‖ ^ 2) ^ t.1.val)

private def coulombDisplacementTerm {k : Fin 6} (t : CoulombCartesianTerm k) (w : Spatial) : ℝ :=
  (∏ i, w (t.2 i)) * (‖w‖ ^ 2) ^ t.1.val

private theorem normSq_eq_sum (x : Spatial) : ‖x‖ ^ 2 = ∑ i : Fin 3, x i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private theorem eval_coulombAngularPolynomial {k : Fin 6} (t : CoulombCartesianTerm k) (x : Spatial) :
    (coulombAngularPolynomial t).eval (fun i => x i) = coulombAngularTerm t x := by
  simp only [coulombAngularPolynomial, coulombAngularTerm, coulombDirectionSquare, map_mul, eval_C,
    map_prod, eval_X, map_pow, map_sum, normSq_eq_sum]

private theorem coulombAngularPolynomial_homogeneous {k : Fin 6} (t : CoulombCartesianTerm k) :
    (coulombAngularPolynomial t).IsHomogeneous k.val := by
  by_cases h : 2 * t.1.val ≤ k.val
  · have hSquare : coulombDirectionSquare.IsHomogeneous 2 :=
      IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2
    have hProd : (∏ i, (X (R := ℝ) (t.2 i))).IsHomogeneous (legendrePower k t.1) := by
      have h' := IsHomogeneous.prod Finset.univ (fun i => X (R := ℝ) (t.2 i)) (fun _ => 1)
        (fun i _ => isHomogeneous_X ℝ (t.2 i))
      simpa using h'
    have h' := (hProd.mul (hSquare.pow t.1.val)).C_mul (legendreCoefficient k t.1)
    have hExp : legendrePower k t.1 + 2 * t.1.val = k.val := by unfold legendrePower; omega
    rwa [hExp] at h'
  · have hCoeff : legendreCoefficient k t.1 = 0 := by
      have h' (k : Fin 6) (j : Fin 3) (h : ¬ 2 * j.val ≤ k.val) :
          legendreCoefficient k j = 0 := by
        fin_cases k <;> fin_cases j <;> first | exact False.elim (h (by decide)) | rfl
      exact h' k t.1 h
    rw [coulombAngularPolynomial, hCoeff, map_zero, zero_mul]
    exact isHomogeneous_zero _ _ _

private theorem contDiff_coulombAngularTerm {k : Fin 6} (t : CoulombCartesianTerm k) :
    ContDiff ℝ 2 (coulombAngularTerm t) := by
  classical
  have hProd (s : Finset (Fin (legendrePower k t.1))) :
      ContDiff ℝ 2 (fun x : Spatial => ∏ i ∈ s, x (t.2 i)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const (c := (1 : ℝ)))
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (EuclideanSpace.proj (t.2 i)).contDiff.mul ih
  exact contDiff_const.mul ((hProd Finset.univ).mul ((contDiff_norm_sq ℝ).pow _))

private theorem continuous_coulombDisplacementTerm {k : Fin 6} (t : CoulombCartesianTerm k) :
    Continuous (coulombDisplacementTerm t) :=
  (continuous_finset_prod _ fun i _ => (EuclideanSpace.proj (t.2 i)).continuous).mul
    ((continuous_norm.pow 2).pow _)

private theorem norm_coulombDisplacementTerm_le {k : Fin 6}
    (t : CoulombCartesianTerm k) (w : Spatial) :
    ‖coulombDisplacementTerm t w‖ ≤ ‖w‖ ^ (legendrePower k t.1 + 2 * t.1.val) := by
  unfold coulombDisplacementTerm
  rw [norm_mul, norm_prod, norm_pow, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (∏ _ : Fin (legendrePower k t.1), ‖w‖) * (‖w‖ ^ 2) ^ t.1.val :=
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => PiLp.norm_apply_le w (t.2 i))) (by positivity)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]

private theorem sum_coulombCartesianTerm_at_rank (k : Fin 6) (j : Fin 3) (x w : Spatial) :
    (∑ a : Fin (legendrePower k j) → Fin 3,
      coulombDisplacementTerm (k := k) ⟨j, a⟩ w * coulombAngularTerm ⟨j, a⟩ x) =
      legendreCoefficient k j * ⟪w, x⟫_ℝ ^ legendrePower k j *
        (‖w‖ ^ 2 * ‖x‖ ^ 2) ^ j.val := by
  have hInner : ⟪w, x⟫_ℝ = ∑ i, w i * x i := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rfl
  rw [hInner, Fintype.sum_pow]
  simp only [coulombDisplacementTerm, coulombAngularTerm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_mul_distrib, mul_pow]
  ring

private theorem coulombDirectionReal_eq_cartesian (w : Spatial) (k : Fin 6) (x : Spatial) :
    coulombDirectionReal w k x =
      ∑ t : CoulombCartesianTerm k, coulombDisplacementTerm t w * coulombAngularTerm t x := by
  rw [Fintype.sum_sigma]
  simp_rw [sum_coulombCartesianTerm_at_rank]
  rw [Fin.sum_univ_three]
  let A := ⟪w, x⟫_ℝ
  let B := ‖w‖ ^ 2 * ‖x‖ ^ 2
  change ![1, (-1 : ℝ) * A, (3 / 2) * A ^ 2 + (-1 / 2) * B,
    (-5 / 2) * A ^ 3 + (3 / 2) * (A * B),
    (35 / 8) * A ^ 4 + (-30 / 8) * (A ^ 2 * B) + (3 / 8) * B ^ 2,
    (-63 / 8) * A ^ 5 + (70 / 8) * (A ^ 3 * B) + (-15 / 8) * (A * B ^ 2)] k = _
  fin_cases k <;> simp [legendreCoefficient, legendrePower, A, B] <;> ring

section Weighted

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (w : X → Spatial) (W : X → ℂ)

private theorem integrable_coulombDisplacementTerm_mul {k : Fin 6} (t : CoulombCartesianTerm k)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ) :
    Integrable (fun p => (coulombDisplacementTerm t (w p) : ℂ) * W p) μ := by
  apply hMoment.mono' (((Complex.continuous_ofReal.comp
    (continuous_coulombDisplacementTerm t)).measurable.comp hw).mul hW).aestronglyMeasurable
  filter_upwards with p
  change ‖(coulombDisplacementTerm t (w p) : ℂ) * W p‖ ≤ _
  rw [norm_mul, Complex.norm_real, mul_comm _ ‖W p‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hDeg : legendrePower k t.1 + 2 * t.1.val ≤ 5 := by
    have hk := k.isLt
    have hj := t.1.isLt
    unfold legendrePower
    omega
  exact (norm_coulombDisplacementTerm_le t _).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hDeg))

/-- The finite real polynomial obtained by integrating the signed complex
overlap against each displacement coefficient and taking its real part. -/
def integratedCoulombDirectionPolynomial (k : Fin 6) : MvPolynomial (Fin 3) ℝ :=
  ∑ t : CoulombCartesianTerm k,
    C (∫ p, coulombDisplacementTerm t (w p) * (W p).re ∂μ) * coulombAngularPolynomial t

theorem integratedCoulombDirectionPolynomial_isHomogeneous (k : Fin 6) :
    (integratedCoulombDirectionPolynomial μ w W k).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun t _ => (coulombAngularPolynomial_homogeneous t).C_mul _

private theorem eval_integratedCoulombDirectionPolynomial_eq_sum (k : Fin 6) (x : Spatial) :
    (integratedCoulombDirectionPolynomial μ w W k).eval (fun i => x i) =
      ∑ t : CoulombCartesianTerm k,
        (∫ p, coulombDisplacementTerm t (w p) * (W p).re ∂μ) * coulombAngularTerm t x := by
  simp only [integratedCoulombDirectionPolynomial, map_sum, map_mul, eval_C,
    eval_coulombAngularPolynomial]

theorem contDiff_eval_integratedCoulombDirectionPolynomial (k : Fin 6) :
    ContDiff ℝ 2 (fun x : Spatial =>
      (integratedCoulombDirectionPolynomial μ w W k).eval (fun i => x i)) := by
  simp_rw [eval_integratedCoulombDirectionPolynomial_eq_sum]
  exact ContDiff.sum fun t _ => contDiff_const.mul (contDiff_coulombAngularTerm t)

private theorem integrable_coulombDirectionReal_mul (k : Fin 6) (x : Spatial)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ) :
    Integrable (fun p => (coulombDirectionReal (w p) k x : ℂ) * W p) μ := by
  simp_rw [coulombDirectionReal_eq_cartesian, Complex.ofReal_sum, Finset.sum_mul]
  apply integrable_finset_sum
  intro t _
  simp_rw [Complex.ofReal_mul, mul_right_comm _ (coulombAngularTerm t x : ℂ)]
  exact (integrable_coulombDisplacementTerm_mul μ w W t hw hW hMoment).mul_const _

/-- The finite coefficient integral equals the exact real part of the
physical weighted integral, on arbitrary real directions. -/
theorem eval_integratedCoulombDirectionPolynomial (k : Fin 6) (x : Spatial)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ) :
    (integratedCoulombDirectionPolynomial μ w W k).eval (fun i => x i) =
      (∫ p, (coulombDirectionReal (w p) k x : ℂ) * W p ∂μ).re := by
  have hRe := integral_re (integrable_coulombDirectionReal_mul μ w W k x hw hW hMoment)
  change (∫ p, ((coulombDirectionReal (w p) k x : ℂ) * W p).re ∂μ) =
    (∫ p, (coulombDirectionReal (w p) k x : ℂ) * W p ∂μ).re at hRe
  rw [← hRe]
  change _ = ∫ p, ((coulombDirectionReal (w p) k x : ℂ) * W p).re ∂μ
  simp_rw [Complex.re_ofReal_mul, coulombDirectionReal_eq_cartesian, Finset.sum_mul,
    mul_right_comm _ (coulombAngularTerm _ x)]
  rw [integral_finset_sum _ fun t _ => ?_]
  · rw [eval_integratedCoulombDirectionPolynomial_eq_sum]
    exact Finset.sum_congr rfl fun t _ => (integral_mul_const _ _).symm
  · exact ((integrable_coulombDisplacementTerm_mul μ w W t hw hW hMoment).re.congr
      (ae_of_all _ fun p => Complex.re_ofReal_mul _ _)).mul_const _

theorem trace_eval_integratedCoulombDirectionPolynomial (k : Fin 6) (x : Spatial)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ) :
    (spatialHessianMatrix (fun y : Spatial =>
      (integratedCoulombDirectionPolynomial μ w W k).eval (fun i => y i)) x).trace = 0 := by
  let b (t : CoulombCartesianTerm k) (p : X) := coulombDisplacementTerm t (w p) * (W p).re
  have hb (t : CoulombCartesianTerm k) : Integrable (b t) μ :=
    (integrable_coulombDisplacementTerm_mul μ w W t hw hW hMoment).re.congr
      (ae_of_all _ fun p => Complex.re_ofReal_mul _ _)
  have hEval (y : Spatial) : (∫ p, ∑ t, b t p * coulombAngularTerm t y ∂μ) =
      (integratedCoulombDirectionPolynomial μ w W k).eval (fun i => y i) := by
    rw [eval_integratedCoulombDirectionPolynomial_eq_sum,
      integral_finset_sum _ fun t _ => (hb t).mul_const _]
    exact Finset.sum_congr rfl fun t _ => integral_mul_const _ _
  rw [← funext hEval, trace_hessian_integral_separated μ coulombAngularTerm b
    contDiff_coulombAngularTerm hb]
  have hKernel (p : X) : (fun y => ∑ t, b t p * coulombAngularTerm t y) =
      fun y => (W p).re * coulombDirectionReal (w p) k y := by
    ext y
    rw [coulombDirectionReal_eq_cartesian, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by dsimp only [b]; ring
  simp_rw [hKernel, trace_spatialHessianMatrix_const_mul (contDiff_coulombDirectionReal _ _).contDiffAt,
    trace_spatialHessianMatrix_coulombDirectionReal, mul_zero, integral_zero]

end Weighted

private def groundOverlap {k : ℕ} (u v : sobolevGraphClosure k)
    (s : Spins k) (b c : ℂ) (p : Positions k) : ℂ :=
  conj (b * u.val (s, none) p) * (c * v.val (s, none) p)

private theorem measurable_groundOverlap {k : ℕ} (u v : sobolevGraphClosure k)
    (s : Spins k) (b c : ℂ) : Measurable (groundOverlap u v s b c) :=
  (continuous_star.measurable.comp (measurable_const.mul (Lp.stronglyMeasurable (u.val (s, none))).measurable)).mul
    (measurable_const.mul (Lp.stronglyMeasurable (v.val (s, none))).measurable)

private theorem integrable_groundOverlap_fifthMoment
    (m : Molecule) (Z : Configuration m) {k : ℕ} (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u v : sobolevGraphClosure k) (hu : IsClosedFragmentGroundMinimizer m Z k u)
    (hv : IsClosedFragmentGroundMinimizer m Z k v) (s : Spins k) (b c : ℂ) :
    Integrable (fun p => ‖groundOverlap u v s b c p‖ * (1 + ‖p‖) ^ 5) := by
  let K : Positions k → ℂ := fun p => ((1 + ‖p‖) ^ 5 : ℝ)
  have hK : Continuous K := Complex.continuous_ofReal.comp ((continuous_const.add continuous_norm).pow 5)
  have hNorm (p : Positions k) : ‖K p‖ = (1 + ‖p‖) ^ 5 := by
    simp only [K, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖p‖) ^ 5)]
  obtain ⟨hRe, hIm⟩ := integrable_ground_weighted_multipole m Z hk hkN u v hu hv s b c K hK
    zero_le_one 5 (fun p => by rw [hNorm, one_mul])
  have h : Integrable (fun p => groundOverlap u v s b c p * K p) := by
    refine (hRe.add (hIm.const_mul Complex.I)).congr (ae_of_all _ fun p => ?_)
    let W := groundOverlap u v s b c p
    change W.re • K p + Complex.I * (W.im • K p) = W * K p
    simp only [Complex.real_smul]
    calc
      _ = (↑W.re + ↑W.im * Complex.I) * K p := by ring
      _ = _ := by rw [Complex.re_add_im]
  simpa only [norm_mul, hNorm] using h.norm

section BodyFrame

variable {n : ℕ} {ι : Type*} [Fintype ι]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
  (z z' : ι → ℂ)

local notation "X₀" => Positions S.card × Positions (n - S.card)
local notation "I₁" => FragmentChargeIndex m ν false S.card
local notation "I₂" => FragmentChargeIndex m ν true (n - S.card)

private def groundFrameDisplacement (i : I₁) (j : I₂) (p : X₀) : Spatial :=
  U₂ (bodyFrameChargePosition m ν true Z₂ p.2 j) - U₁ (bodyFrameChargePosition m ν false Z₁ p.1 i)

private def groundFrameOverlap (s : Spins n) (p : X₀) : ℂ :=
  conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p

private def groundFrameChargeProduct (i : I₁) (j : I₂) : ℝ :=
  fragmentPointCharge m ν false i * fragmentPointCharge m ν true j

private theorem continuous_rotatedChargePosition (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (i : FragmentChargeIndex m ν side k) :
    Continuous (fun p : Positions k => U (bodyFrameChargePosition m ν side Z p i)) := by
  apply U.continuous.comp
  cases i
  · exact continuous_const
  · exact continuous_apply _

private theorem continuous_groundFrameDisplacement (i : I₁) (j : I₂) :
    Continuous (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j) :=
  ((continuous_rotatedChargePosition m ν true Z₂ U₂ j).comp continuous_snd).sub
    ((continuous_rotatedChargePosition m ν false Z₁ U₁ i).comp continuous_fst)

private theorem measurable_groundFrameOverlap (s : Spins n) :
    Measurable (groundFrameOverlap S u v z z' s) := by
  have h (c : ι → ℂ) : Measurable (bodyFrameProductSumValue S u v c s) := by
    unfold bodyFrameProductSumValue
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (((Lp.stronglyMeasurable ((u i).val ((electronicClusterSpinSplit S s).1, none))).measurable.comp
        measurable_fst).mul
       ((Lp.stronglyMeasurable ((v i).val ((electronicClusterSpinSplit S s).2, none))).measurable.comp
        measurable_snd))
  exact (continuous_star.measurable.comp (h z)).mul (h z')

private theorem norm_rotatedChargePosition_le (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (i : FragmentChargeIndex m ν side k) (p : Positions k) :
    ‖U (bodyFrameChargePosition m ν side Z p i)‖ ≤ (1 + ∑ a, ‖Z.val a‖) * (1 + ‖p‖) := by
  rw [U.norm_map]
  have hsum : 0 ≤ ∑ a, ‖Z.val a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  cases i with
  | inl a =>
    change ‖Z.val a‖ ≤ _
    have hle := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ a)
    nlinarith [norm_nonneg p, mul_nonneg hsum (norm_nonneg p)]
  | inr a =>
    change ‖p a‖ ≤ _
    have hle := norm_le_pi_norm p a
    nlinarith [norm_nonneg p, mul_nonneg hsum (norm_nonneg p)]

variable (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 1600000 in
private theorem integrable_groundFrameDisplacementMoment (i : I₁) (j : I₂) (s : Spins n) :
    Integrable (fun p => ‖groundFrameOverlap S u v z z' s p‖ *
      (1 + ‖groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j p‖) ^ 5) := by
  let w := groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j
  let G (p : X₀) : ℂ := ((1 + ‖w p‖) ^ 5 : ℝ)
  have hG : Measurable G := (Complex.continuous_ofReal.comp
    ((continuous_const.add (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j).norm).pow 5)).measurable
  have hGnorm (p : X₀) : ‖G p‖ = (1 + ‖w p‖) ^ 5 := by
    simp only [G, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 + ‖w p‖) ^ 5)]
  let P := groundFrameOverlap S u v z z' s
  suffices h : Integrable (fun p => P p * G p) by simpa only [P, w, norm_mul, hGnorm] using h.norm
  let f := bodyFrameProductWeightLeft S u z z' s
  let g := bodyFrameProductWeightRight S v s
  let B₁ := 1 + ∑ a, ‖Z₁.val a‖
  let B₂ := 1 + ∑ a, ‖Z₂.val a‖
  have hBound (p : X₀) : 1 + ‖w p‖ ≤ (1 + B₁ + B₂) * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) := by
    have ha : 1 ≤ 1 + ‖p.1‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hb : 1 ≤ 1 + ‖p.2‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hA := le_mul_of_one_le_right (show 0 ≤ 1 + ‖p.1‖ by positivity) hb
    have hB := le_mul_of_one_le_left (show 0 ≤ 1 + ‖p.2‖ by positivity) ha
    have hOne := ha.trans hA
    calc
      _ ≤ 1 + (‖U₂ (bodyFrameChargePosition m ν true Z₂ p.2 j)‖ +
        ‖U₁ (bodyFrameChargePosition m ν false Z₁ p.1 i)‖) := add_le_add_left (norm_sub_le _ _) _
      _ ≤ 1 + (B₂ * (1 + ‖p.2‖) + B₁ * (1 + ‖p.1‖)) := add_le_add_left
        (add_le_add (norm_rotatedChargePosition_le m ν true Z₂ U₂ j p.2)
          (norm_rotatedChargePosition_le m ν false Z₁ U₁ i p.1)) _
      _ ≤ _ := by
        calc
          _ ≤ (1 + ‖p.1‖) * (1 + ‖p.2‖) +
             (B₂ * ((1 + ‖p.1‖) * (1 + ‖p.2‖)) + B₁ * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) :=
            add_le_add hOne (add_le_add
              (mul_le_mul_of_nonneg_left hB (by dsimp [B₂]; positivity))
              (mul_le_mul_of_nonneg_left hA (by dsimp [B₁]; positivity)))
          _ = _ := by ring
  have hEach (ij : ι × ι) : Integrable (fun p : X₀ => f ij p.1 * g ij p.2 * G p) := by
    have hf : Integrable (fun p => ‖f ij p‖ * (1 + ‖p‖) ^ 5) :=
      integrable_groundOverlap_fifthMoment _ Z₁ h₁ hNe₁ _ _ (hu ij.1) (hu ij.2)
        (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2)
    have hg : Integrable (fun p => ‖g ij p‖ * (1 + ‖p‖) ^ 5) := by
      simpa only [g, bodyFrameProductWeightRight, groundOverlap, one_mul] using
        integrable_groundOverlap_fifthMoment _ Z₂ h₂ hNe₂ _ _ (hv ij.1) (hv ij.2)
          (electronicClusterSpinSplit S s).2 1 1
    have hf₀ : Measurable (f ij) := measurable_groundOverlap _ _ _ _ _
    have hg₀ : Measurable (g ij) := by
      unfold g bodyFrameProductWeightRight
      exact (continuous_star.measurable.comp (Lp.stronglyMeasurable
        ((v ij.1).val ((electronicClusterSpinSplit S s).2, none))).measurable).mul
        (Lp.stronglyMeasurable ((v ij.2).val ((electronicClusterSpinSplit S s).2, none))).measurable
    rw [Measure.volume_eq_prod]
    apply ((hf.mul_prod hg).const_mul ((1 + B₁ + B₂) ^ 5)).mono'
      (((hf₀.comp measurable_fst).mul (hg₀.comp measurable_snd)).mul hG).aestronglyMeasurable
    filter_upwards with p
    rw [norm_mul, norm_mul, hGnorm]
    calc
      _ ≤ (‖f ij p.1‖ * ‖g ij p.2‖) * ((1 + B₁ + B₂) * ((1 + ‖p.1‖) * (1 + ‖p.2‖))) ^ 5 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hBound p) _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by simp only [mul_pow]; ring
  refine (integrable_finset_sum (Finset.univ : Finset (ι × ι)) fun ij _ => hEach ij).congr
    (ae_of_all _ fun p => ?_)
  change (∑ ij, (f ij p.1 * g ij p.2) * G p) = groundFrameOverlap S u v z z' s p * G p
  rw [← Finset.sum_mul, groundFrameOverlap, bodyFrameProductSum_cross_eq_sum_weights]

/-- The real polynomial of the physical permanent interaction at an arbitrary
direction, after all electronic and spin integrations in the body frame. -/
def bodyFrameGroundCoulombHarmonicPolynomial (k : Fin 6) : MvPolynomial (Fin 3) ℝ :=
  ∑ s : Spins n, ∑ i : I₁, ∑ j : I₂,
    C (groundFrameChargeProduct m ν S i j) *
      integratedCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j)
        (groundFrameOverlap S u v z z' s) k

theorem bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous (k : Fin 6) :
    (bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z' k).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    IsHomogeneous.sum _ _ _ fun _ _ => (integratedCoulombDirectionPolynomial_isHomogeneous _ _ _ _).C_mul _

/-- The real homogeneous direction function. Its restriction to the unit
sphere is the exact permanent multipole coefficient. -/
def bodyFrameGroundCoulombDirection (k : Fin 6) (x : Spatial) : ℝ :=
  (bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z' k).eval (fun i => x i)

private theorem bodyFrameGroundCoulombDirection_eq_sum (k : Fin 6) (x : Spatial) :
    bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k x =
      ∑ s : Spins n, ∑ i : I₁, ∑ j : I₂, groundFrameChargeProduct m ν S i j *
        (integratedCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j)
          (groundFrameOverlap S u v z z' s) k).eval (fun a => x a) := by
  simp only [bodyFrameGroundCoulombDirection, bodyFrameGroundCoulombHarmonicPolynomial, map_sum,
    map_mul, eval_C]

theorem contDiff_bodyFrameGroundCoulombDirection (k : Fin 6) :
    ContDiff ℝ 2 (bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k) := by
  rw [funext (bodyFrameGroundCoulombDirection_eq_sum m ν Z₁ Z₂ S U₁ U₂ u v z z' k)]
  exact ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => ContDiff.sum fun _ _ =>
    contDiff_const.mul (contDiff_eval_integratedCoulombDirectionPolynomial _ _ _ _)

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 1600000 in
theorem trace_bodyFrameGroundCoulombDirection (k : Fin 6) (x : Spatial) :
    (spatialHessianMatrix (bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k) x).trace = 0 := by
  let F (s : Spins n) (i : I₁) (j : I₂) (x : Spatial) := groundFrameChargeProduct m ν S i j *
    (integratedCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j)
      (groundFrameOverlap S u v z z' s) k).eval (fun a => x a)
  have hSmooth (s : Spins n) (i : I₁) (j : I₂) :
      ContDiffAt ℝ 2 (F s i j) x :=
    (contDiff_const.mul (contDiff_eval_integratedCoulombDirectionPolynomial _ _ _ _)).contDiffAt
  have hTrace (s : Spins n) (i : I₁) (j : I₂) : (spatialHessianMatrix (F s i j) x).trace = 0 := by
    dsimp only [F]
    rw [trace_spatialHessianMatrix_const_mul (contDiff_eval_integratedCoulombDirectionPolynomial _ _ _ _).contDiffAt,
      trace_eval_integratedCoulombDirectionPolynomial _ _ _ _ _
        (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j).measurable
        (measurable_groundFrameOverlap S u v z z' s)
        (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U₁ U₂ u v z z' h₁ h₂ hNe₁ hNe₂ hu hv i j s),
      mul_zero]
  change (spatialHessianMatrix (bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k) x).trace = _
  rw [funext (bodyFrameGroundCoulombDirection_eq_sum m ν Z₁ Z₂ S U₁ U₂ u v z z' k)]
  change (spatialHessianMatrix (fun y => ∑ s, ∑ i, ∑ j, F s i j y) x).trace = 0
  rw [trace_integrated_finset_sum Finset.univ _ x
    (fun s => ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => hSmooth s i j)]
  apply Finset.sum_eq_zero
  intro s _
  rw [trace_integrated_finset_sum Finset.univ _ x (fun i => ContDiffAt.sum fun j _ => hSmooth s i j)]
  apply Finset.sum_eq_zero
  intro i _
  rw [trace_integrated_finset_sum Finset.univ _ x (hSmooth s i)]
  exact Finset.sum_eq_zero fun j _ => hTrace s i j

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 2000000 in
theorem bodyFrameGroundCoulombDirection_eq_integrated (k : Fin 6) (x : Spatial) :
    bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k x =
      (bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z' (fun a => (x a : ℂ)) k).re := by
  let K (s : Spins n) (i : I₁) (j : I₂) (p : X₀) : ℂ :=
    (coulombDirectionReal (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j p) k x : ℂ) *
      groundFrameOverlap S u v z z' s p
  have hInt (s : Spins n) (i : I₁) (j : I₂) : Integrable (K s i j) :=
    integrable_coulombDirectionReal_mul _ _ _ k x
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j).measurable
      (measurable_groundFrameOverlap S u v z z' s)
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U₁ U₂ u v z z' h₁ h₂ hNe₁ hNe₂ hu hv i j s)
  rw [bodyFrameGroundCoulombDirection_eq_sum, bodyFrameComplexCoulombCoefficient, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hEval (i : I₁) (j : I₂) :
      (integratedCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j)
          (groundFrameOverlap S u v z z' s) k).eval (fun a => x a) = (∫ p, K s i j p).re :=
    eval_integratedCoulombDirectionPolynomial _ _ _ k x
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j).measurable
      (measurable_groundFrameOverlap S u v z z' s)
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U₁ U₂ u v z z' h₁ h₂ hNe₁ hNe₂ hu hv i j s)
  simp_rw [hEval, ← Complex.re_ofReal_mul, ← Complex.re_sum, ← integral_const_mul]
  let H (i : I₁) (j : I₂) (p : X₀) : ℂ := (groundFrameChargeProduct m ν S i j : ℂ) * K s i j p
  change (∑ i, ∑ j, ∫ p, H i j p).re = _
  have hInner (i : I₁) : (∫ p, ∑ j, H i j p) = ∑ j, ∫ p, H i j p :=
    integral_finset_sum _ fun j _ => (hInt s i j).const_mul _
  simp_rw [← hInner]
  rw [← integral_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (hInt s i j).const_mul _]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [chargeCoulombDirectionPolynomial, map_sum, map_mul, eval_C, eval_coulombDirectionPolynomial_eq_real,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    dsimp only [H, K, groundFrameChargeProduct, groundFrameDisplacement, groundFrameOverlap]
    ring

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- On the unit sphere the integrated real polynomial gives the matrix
element used in the physical multipole expansion. -/
theorem bodyFrameGroundCoulombDirection_of_unit (k : Fin 6) (e : Spatial) (he : ‖e‖ = 1) :
    bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k e =
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun i => rotateClosedForm S.card U₁ (u i))
        (fun i => rotateClosedForm (n - S.card) U₂ (v i)) z z' e k).re := by
  rw [bodyFrameGroundCoulombDirection_eq_integrated m ν Z₁ Z₂ S U₁ U₂ u v z z'
    h₁ h₂ hNe₁ hNe₂ hu hv, bodyFrameComplexCoulombCoefficient_of_unit _ _ _ _ _ _ _ _ _ _ _ e he]

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit
    (k : Fin 6) (e : Spatial) (he : ‖e‖ = 1) :
    (bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z' k).eval (fun a => e a) =
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun i => rotateClosedForm S.card U₁ (u i))
        (fun i => rotateClosedForm (n - S.card) U₂ (v i)) z z' e k).re :=
  bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂ u v z z'
    h₁ h₂ hNe₁ hNe₂ hu hv k e he

private theorem homogeneous_real_eval_scale {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : ℝ) (x : Spatial) :
    p.eval (fun i => (t • x) i) = t ^ d * p.eval (fun i => x i) := by
  simp only [PiLp.smul_apply, smul_eq_mul, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hDeg : ∑ i, a i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp ha)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDeg]
  ring

theorem bodyFrameGroundCoulombDirection_smul (k : Fin 6) (x : Spatial) (t : ℝ) :
    bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k (t • x) =
      t ^ k.val * bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k x :=
  homogeneous_real_eval_scale (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous
    m ν Z₁ Z₂ S U₁ U₂ u v z z' k) t x

/-- The exact homogeneous extension of a fixed ground-state permanent
interaction multipole to exterior separation vectors. -/
def bodyFrameGroundExteriorCoulombMultipole (k : Fin 6) : Spatial → ℝ :=
  exteriorHomogeneousPotential k.val (bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k)

theorem bodyFrameGroundExteriorCoulombMultipole_smul (k : Fin 6) (x : Spatial) {t : ℝ} (ht : 0 < t) :
    bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k (t • x) =
      t ^ (-((k.val : ℤ) + 1)) * bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k x :=
  exteriorHomogeneousPotential_smul k.val
    (fun y c _ => bodyFrameGroundCoulombDirection_smul m ν Z₁ Z₂ S U₁ U₂ u v z z' k y c) x ht

theorem contDiffOn_bodyFrameGroundExteriorCoulombMultipole (k : Fin 6) :
    ContDiffOn ℝ 2 (bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k) {x | x ≠ 0} := by
  intro x hx
  have hx₀ : x ≠ 0 := hx
  let ℓ : ℤ := -(2 * (k.val : ℤ) + 1)
  have h : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ (ℓ : ℝ)) x :=
    (contDiffAt_norm ℝ hx₀).rpow_const_of_ne (norm_ne_zero_iff.mpr hx₀)
  have h' : ContDiffAt ℝ 2 (fun y : Spatial => ‖y‖ ^ ℓ) x := by simpa only [Real.rpow_intCast] using h
  exact (h'.mul (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k).contDiffAt).contDiffWithinAt

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem trace_bodyFrameGroundExteriorCoulombMultipole_zero (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k) x).trace = 0 :=
  trace_spatialHessianMatrix_exteriorHomogeneousPotential_of_ne_zero k.val hx
    (fun y t _ => bodyFrameGroundCoulombDirection_smul m ν Z₁ Z₂ S U₁ U₂ u v z z' k y t)
    (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' k).contDiffAt
    (trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' h₁ h₂ hNe₁ hNe₂ hu hv k x)

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 1000000 in
theorem bodyFrameGroundExteriorCoulombMultipole_eq_physical (k : Fin 6) {x : Spatial} (hx : x ≠ 0) :
    bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k x =
      ‖x‖ ^ (-((k.val : ℤ) + 1)) * (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun i => rotateClosedForm S.card U₁ (u i))
        (fun i => rotateClosedForm (n - S.card) U₂ (v i)) z z' (‖x‖⁻¹ • x) k).re := by
  let r := ‖x‖
  let e := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact inv_mul_cancel₀ hr.ne'
  have hDecomp : r • e = x := smul_inv_smul₀ hr.ne' x
  let F := bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S U₁ U₂ u v z z' k
  calc
    F x = F (r • e) := congrArg F hDecomp.symm
    _ = r ^ (-((k.val : ℤ) + 1)) * F e :=
      bodyFrameGroundExteriorCoulombMultipole_smul m ν Z₁ Z₂ S U₁ U₂ u v z z' k e hr
    _ = _ := by
      dsimp only [F, bodyFrameGroundExteriorCoulombMultipole, exteriorHomogeneousPotential]
      rw [he, one_zpow, one_mul, bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂ u v z z'
        h₁ h₂ hNe₁ hNe₂ hu hv k e he]

end BodyFrame


private theorem eval_complexified_real_polynomial (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (P.map Complex.ofRealHom).eval (fun i => (x i : ℂ)) = (P.eval x : ℂ) := by
  rw [MvPolynomial.eval_map]
  exact (map_eval₂Hom (RingHom.id ℝ) x Complex.ofRealHom P).symm

private theorem coulombDirectionPolynomial_eq_complexified_cartesian (w : Spatial) (k : Fin 6) :
    coulombDirectionPolynomial w k =
      ∑ t : CoulombCartesianTerm k,
        C (coulombDisplacementTerm t w : ℂ) * (coulombAngularPolynomial t).map Complex.ofRealHom := by
  apply MvPolynomial.funext_set (fun _ : Fin 3 => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro e he
  choose x hx using fun i : Fin 3 => he i (Set.mem_univ i)
  let X : Spatial := WithLp.toLp 2 x
  have hDir : e = fun i => (X i : ℂ) := funext fun i => (hx i).symm
  rw [hDir, eval_coulombDirectionPolynomial_eq_real, coulombDirectionReal_eq_cartesian]
  simp only [map_sum, map_mul, eval_C, eval_complexified_real_polynomial, eval_coulombAngularPolynomial,
    Complex.ofReal_sum, Complex.ofReal_mul]

private theorem integratedCoulombDirectionPolynomial_complex_eval_of_real_weight
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → Spatial) (W : X → ℂ)
    (k : Fin 6) (e : Fin 3 → ℂ)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ)
    (hReal : ∀ p, ((W p).re : ℂ) = W p) :
    let F (p : X) := (coulombDirectionPolynomial (w p) k).eval e * W p
    Integrable F μ ∧
      ((integratedCoulombDirectionPolynomial μ w W k).map Complex.ofRealHom).eval e = ∫ p, F p ∂μ := by
  intro F
  let c (t : CoulombCartesianTerm k) := ((coulombAngularPolynomial t).map Complex.ofRealHom).eval e
  let g (t : CoulombCartesianTerm k) (p : X) := (coulombDisplacementTerm t (w p) : ℂ) * W p
  have hG (t : CoulombCartesianTerm k) : Integrable (g t) μ :=
    integrable_coulombDisplacementTerm_mul μ w W t hw hW hMoment
  have hEq (p : X) : F p = ∑ t, g t p * c t := by
    dsimp only [F]
    rw [coulombDirectionPolynomial_eq_complexified_cartesian, map_sum, Finset.sum_mul]
    simp only [map_mul, eval_C, g, c]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  refine ⟨(integrable_finset_sum _ fun t _ => (hG t).mul_const _).congr (ae_of_all _ (fun p => (hEq p).symm)), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun t _ => (hG t).mul_const _)]
  simp only [integratedCoulombDirectionPolynomial, map_sum, map_mul, MvPolynomial.map_C, eval_C]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((∫ p, coulombDisplacementTerm t (w p) * (W p).re ∂μ : ℝ) : ℂ) * c t =
    ∫ p, g t p * c t ∂μ
  rw [integral_mul_const, ← integral_complex_ofReal]
  apply congrArg (· * c t)
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  simp only [Complex.ofReal_mul, hReal, g]

set_option maxHeartbeats 5000000 in
/-- Complexifying the actual real direction polynomial of a diagonal
ground-vector expectation gives its exact integrated complex matrix
element everywhere, including on the complex null cone. -/
theorem eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (k : Fin 6) (e : Fin 3 → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    ((bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z k).map Complex.ofRealHom).eval e =
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v z z e k := by
  classical
  unfold bodyFrameGroundCoulombHarmonicPolynomial bodyFrameComplexCoulombCoefficient
  simp only [map_sum, map_mul, MvPolynomial.map_C, eval_C]
  refine Finset.sum_congr rfl fun s _ => ?_
  let X := Positions S.card × Positions (n - S.card)
  let W := groundFrameOverlap S u v z z s
  have hReal (p : X) : ((W p).re : ℂ) = W p := by
    simp only [W, groundFrameOverlap, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  let F (i : FragmentChargeIndex m ν false S.card) (j : FragmentChargeIndex m ν true (n - S.card)) (p : X) :=
    (coulombDirectionPolynomial (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j p) k).eval e * W p
  have hPair (i : FragmentChargeIndex m ν false S.card) (j : FragmentChargeIndex m ν true (n - S.card)) :
      Integrable (F i j) ∧
        ((integratedCoulombDirectionPolynomial volume
          (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j) W k).map Complex.ofRealHom).eval e =
          ∫ p, F i j p :=
    integratedCoulombDirectionPolynomial_complex_eval_of_real_weight volume _ W k e
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j).measurable
      (measurable_groundFrameOverlap S u v z z s)
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U₁ U₂ u v z z
        h₁ h₂ hNe₁ hNe₂ hu hv i j s) hReal
  let q (i : FragmentChargeIndex m ν false S.card) (j : FragmentChargeIndex m ν true (n - S.card)) : ℂ :=
    (groundFrameChargeProduct m ν S i j : ℂ)
  change (∑ i, ∑ j, q i j * ((integratedCoulombDirectionPolynomial volume
    (groundFrameDisplacement m ν Z₁ Z₂ S U₁ U₂ i j) W k).map Complex.ofRealHom).eval e) = _
  have hInt (i : FragmentChargeIndex m ν false S.card)
      (j : FragmentChargeIndex m ν true (n - S.card)) : Integrable (fun p => q i j * F i j p) :=
    (hPair i j).1.const_mul _
  have hInner (i : FragmentChargeIndex m ν false S.card) :
      (∑ j, ∫ p, q i j * F i j p) = ∫ p, ∑ j, q i j * F i j p :=
    (integral_finset_sum _ fun j _ => hInt i j).symm
  simp_rw [(hPair _ _).2, ← integral_const_mul, hInner]
  rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  simp only [chargeCoulombDirectionPolynomial, map_sum, map_mul, eval_C, Finset.sum_mul,
    F, q, groundFrameChargeProduct, groundFrameDisplacement, W, groundFrameOverlap, mul_assoc]

end Isomerization
