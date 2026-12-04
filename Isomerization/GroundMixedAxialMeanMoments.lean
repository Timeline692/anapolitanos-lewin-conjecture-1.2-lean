import Isomerization.GroundMixedRankFourDipole
import Isomerization.GroundMixedOctupoleQuadrupoleCubicMoments
import Isomerization.GroundMixedAxialPolynomial
import Isomerization.HarmonicNullConeNonvanishing
import Isomerization.SpatialPolynomialLaplacian

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1800000 in
/-- The compressed mixed moment is the physical charge expectation against
the spin-summed density of the same finite mixture. -/
theorem bodyFrameComplexAxialMixedMoment_eq_density_integral
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hn : 0 < n) (hnN : n ≤ (nuclearFragment m ν side).electrons)
    (u : ι → sobolevGraphClosure n)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z n (u i))
    (α : κ → ℝ) (z : κ → ι → ℂ) (e : Fin 3 → ℂ) (d : ℕ) :
    bodyFrameComplexAxialMixedMoment m ν side Z U u α z e d =
      ∫ p, ((∑ a, α a * fragmentCoefficientDensity u (z a) p : ℝ) : ℂ) *
        bodyFrameComplexAxialChargeMoment m ν side Z U e d p := by
  let K := bodyFrameComplexAxialChargeMoment m ν side Z U e d (k := n)
  let Ψ (a : κ) (s : Spins n) (i : ι) (p : Positions n) := z a i * (u i).val (s, none) p
  let G (a : κ) (ij : ι × ι) (s : Spins n) (p : Positions n) :=
    (conj (Ψ a s ij.1 p) * Ψ a s ij.2 p) * K p
  have hG (a : κ) (ij : ι × ι) (s : Spins n) : Integrable (G a ij s) :=
    integrable_ground_bodyFrameComplexAxialChargeMoment m ν side Z U hn hnN
      (u ij.1) (u ij.2) (hu ij.1) (hu ij.2) s (z a ij.1) (z a ij.2) e d
  have hPoint (a : κ) (p : Positions n) :
      (fragmentCoefficientDensity u (z a) p : ℂ) * K p = ∑ ij : ι × ι, ∑ s, G a ij s p := by
    calc
      _ = ∑ s, ∑ j, ∑ i, G a (i, j) s p := by
        simp only [fragmentCoefficientDensity, Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Finset.mul_sum, G, Ψ]
      _ = ∑ s, ∑ i, ∑ j, G a (i, j) s p :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_comm, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hMoved (a : κ) (ij : ι × ι) (s : Spins n) :
      (∫ p, G a ij s p) = conj (z a ij.1) * (∫ p,
        (conj ((u ij.1).val (s, none) p) * (u ij.2).val (s, none) p) * K p) * z a ij.2 := by
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by simp only [G, Ψ, map_mul]; ring
  change _ = ∫ p, ((∑ a, α a * fragmentCoefficientDensity u (z a) p : ℝ) : ℂ) * K p
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc, hPoint]
  rw [integral_finset_sum _ (fun a _ => (integrable_finset_sum _ fun ij _ =>
      integrable_finset_sum _ fun s _ => hG a ij s).const_mul _)]
  simp only [bodyFrameComplexAxialMixedMoment, bodyFrameComplexAxialGroundMatrix, integral_const_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg (fun c : ℂ => (α a : ℂ) * c) ?_
  rw [integral_finset_sum _ (fun ij _ => integrable_finset_sum _ fun s _ => hG a ij s)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [integral_finset_sum _ (fun s _ => hG a ij s), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => (hMoved a ij s).symm

open private CoulombCartesianTerm legendrePower legendreCoefficient coulombDisplacementTerm
  coulombAngularPolynomial coulombDirectionSquare integrable_coulombDisplacementTerm_mul
  from Isomerization.GroundExteriorCoulombHarmonic in
private theorem eval_complexified_integrated_of_real_on_cone
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : X → Spatial) (f : X → ℝ)
    (ha : Measurable a) (hf : Measurable f)
    (hWeight : Integrable (fun p => ‖f p‖ * (1 + ‖a p‖) ^ 5) μ)
    (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    ((integratedCoulombDirectionPolynomial μ a (fun p => (f p : ℂ)) k).map Complex.ofRealHom).eval e =
      coulombNullConeFactor k * ∫ p, (f p : ℂ) * complexCoulombAxial e (a p) ^ k.val ∂μ := by
  have heq : ∑ i, e i ^ 2 = 0 := he
  have hTerm (t : CoulombCartesianTerm k) :
      ((coulombAngularPolynomial t).map Complex.ofRealHom).eval e =
        (legendreCoefficient k t.1 : ℂ) * ((∏ i, e (t.2 i)) * (0 : ℂ) ^ t.1.val) := by
    simp only [coulombAngularPolynomial, coulombDirectionSquare, map_mul, MvPolynomial.map_C,
      Complex.ofRealHom_eq_coe, eval_C, map_prod, map_X, eval_X, map_pow, map_sum, heq]
  have hInt (t : CoulombCartesianTerm k) : Integrable (fun p =>
      (f p : ℂ) * (coulombDisplacementTerm t (a p) : ℂ)) μ := by
    have hh := integrable_coulombDisplacementTerm_mul μ a (fun p => (f p : ℂ)) t ha
      (Complex.continuous_ofReal.measurable.comp hf) (by simpa only [Complex.norm_real] using hWeight)
    simpa only [mul_comm] using hh
  have hFactor : (legendreCoefficient k 0 : ℂ) = coulombNullConeFactor k := by
    fin_cases k <;> norm_num [legendreCoefficient, coulombNullConeFactor]
  simp only [integratedCoulombDirectionPolynomial, map_sum, map_mul, MvPolynomial.map_C,
    Complex.ofRealHom_eq_coe, eval_C, Complex.ofReal_re, hTerm, Fintype.sum_sigma]
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one,
    zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Finset.sum_const_zero, add_zero, hFactor]
  have hLeg : legendrePower k 0 = k.val := by simp [legendrePower]
  have hRank (p : X) : complexCoulombAxial e (a p) ^ k.val =
      ∑ t : Fin (legendrePower k 0) → Fin 3, (∏ i, e (t i)) *
        (coulombDisplacementTerm (k := k) ⟨0, t⟩ (a p) : ℂ) := by
    rw [← hLeg, complexCoulombAxial, Fintype.sum_pow]
    apply Finset.sum_congr rfl
    intro t _
    simp only [coulombDisplacementTerm, Fin.val_zero, pow_zero, mul_one,
      Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [hRank, Finset.mul_sum]
  rw [integral_finset_sum _ (fun t _ => ((hInt ⟨0, t⟩).const_mul _).congr
    (ae_of_all _ fun _ => by ring)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [show (fun p => (f p : ℂ) * ((∏ i, e (t i)) * (coulombDisplacementTerm
      (k := k) ⟨0, t⟩ (a p) : ℂ))) = (fun p => (∏ i, e (t i)) *
        ((coulombDisplacementTerm (k := k) ⟨0, t⟩ (a p) * f p : ℝ) : ℂ)) from by
      funext p; rw [Complex.ofReal_mul]; ring,
    integral_const_mul, integral_complex_ofReal]
  ring

/-- The real homogeneous direction polynomial obtained from the signed
charge distribution of the finite mixture in the original fragment frame. -/
def bodyFrameMixedFragmentDirectionPolynomial
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : ι → sobolevGraphClosure n)
    (α : κ → ℝ) (z : κ → ι → ℂ) (k : Fin 6) : MvPolynomial (Fin 3) ℝ :=
  ∑ j : FragmentChargeIndex m ν side n, C (fragmentPointCharge m ν side j) *
    integratedCoulombDirectionPolynomial volume (fun p : Positions n => bodyFrameChargePosition m ν side Z p j)
      (fun p => ((∑ a, α a * fragmentCoefficientDensity u (z a) p : ℝ) : ℂ)) k

section Fragment

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
  (Z : Configuration (nuclearFragment m ν side))
  (u : ι → sobolevGraphClosure n) (α : κ → ℝ) (z : κ → ι → ℂ)

local notation "P" => bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z
local notation "q" => fragmentPointCharge m ν side (n := n)
local notation "x" => bodyFrameChargePosition m ν side Z (k := n)
local notation "f" => fun p : Positions n => ∑ a, α a * fragmentCoefficientDensity u (z a) p

theorem bodyFrameMixedFragmentDirectionPolynomial_isHomogeneous (k : Fin 6) :
    (P k).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun _ _ => (integratedCoulombDirectionPolynomial_isHomogeneous _ _ _ _).C_mul _

private theorem measurable_mixedDensity : Measurable (f) := by
  refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
  unfold fragmentCoefficientDensity
  exact Finset.measurable_sum _ fun s _ =>
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Lp.stronglyMeasurable ((u i).val (s, none))).measurable).norm.pow_const 2

variable (hn : 0 < n) (hnN : n ≤ (nuclearFragment m ν side).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z n (u i))

open private continuous_bodyFrameChargePosition norm_bodyFrameChargePosition_le
  from Isomerization.GroundMixedOctupoleQuadrupoleMoments in
include hn hnN hu in
private theorem mixedDensity_weight (j : FragmentChargeIndex m ν side n) :
    Measurable (fun p => x p j) ∧ Integrable (fun p => ‖f p‖ * (1 + ‖x p j‖) ^ 5) := by
  have hx := continuous_bodyFrameChargePosition m ν side Z j
  refine ⟨hx.measurable, ?_⟩
  let K (p : Positions n) := (1 + ‖x p j‖) ^ (5 : ℕ)
  let B := 1 + (1 + ∑ i, ‖Z.val i‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : Continuous K := (continuous_const.add hx.norm).pow _
  have hKp (p : Positions n) : 0 ≤ K p := by dsimp [K]; positivity
  have hGrowth (p : Positions n) : ‖K p‖ ≤ B ^ 5 * (1 + ‖p‖) ^ 5 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hKp p), ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := norm_bodyFrameChargePosition_le m ν side Z p j
    dsimp only [B]
    linarith [norm_nonneg p]
  have hInt := integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hn hnN u hu z α K
    hK (pow_nonneg hB 5) 5 hGrowth
  exact hInt.norm.congr (ae_of_all _ fun p => by
    change ‖f p * K p‖ = _
    rw [norm_mul, Real.norm_eq_abs (K p), abs_of_nonneg (hKp p)])

open private integrable_coulombDirectionReal_mul from Isomerization.GroundExteriorCoulombHarmonic in
include hn hnN hu in
theorem eval_bodyFrameMixedFragmentDirectionPolynomial (k : Fin 6) (e : Spatial) :
    (P k).eval (fun i => e i) = ∫ p, f p * ∑ j, q j * coulombDirectionReal (x p j) k e := by
  have hf := measurable_mixedDensity (n := n) u α z
  have hInt (j : FragmentChargeIndex m ν side n) :
      Integrable (fun p => f p * coulombDirectionReal (x p j) k e) := by
    obtain ⟨ha, hW⟩ := mixedDensity_weight m ν side Z u α z hn hnN hu j
    have h := integrable_coulombDirectionReal_mul volume (fun p => x p j) (fun p => (f p : ℂ)) k e
      ha (Complex.continuous_ofReal.measurable.comp hf) (by simpa only [Complex.norm_real] using hW)
    refine h.re.congr (ae_of_all _ fun p => ?_)
    change ((coulombDirectionReal (x p j) k e : ℂ) * (f p : ℂ)).re = f p * coulombDirectionReal (x p j) k e
    rw [Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm]
  have hOne (j : FragmentChargeIndex m ν side n) :
      (integratedCoulombDirectionPolynomial volume (fun p => x p j) (fun p => (f p : ℂ)) k).eval
        (fun i => e i) = ∫ p, f p * coulombDirectionReal (x p j) k e := by
    obtain ⟨ha, hW⟩ := mixedDensity_weight m ν side Z u α z hn hnN hu j
    rw [eval_integratedCoulombDirectionPolynomial volume (fun p => x p j) (fun p => (f p : ℂ))
      k e ha (Complex.continuous_ofReal.measurable.comp hf)
      (by simpa only [Complex.norm_real] using hW)]
    simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re, mul_comm]
  simp only [bodyFrameMixedFragmentDirectionPolynomial, map_sum, map_mul, eval_C, hOne,
    Finset.mul_sum, mul_left_comm (f _) (q _)]
  rw [integral_finset_sum _ (fun j _ => (hInt j).const_mul _)]
  simp only [integral_const_mul]

include hn hnN hu in
theorem trace_bodyFrameMixedFragmentDirectionPolynomial (k : Fin 6) (e : Spatial) :
    (spatialHessianMatrix (fun y : Spatial => (P k).eval (fun i => y i)) e).trace = 0 := by
  let F (j : FragmentChargeIndex m ν side n) (y : Spatial) :=
    q j * (integratedCoulombDirectionPolynomial volume (fun p => x p j) (fun p => (f p : ℂ)) k).eval (fun i => y i)
  have hDef (y : Spatial) : (P k).eval (fun i => y i) = ∑ j, F j y := by
    simp only [bodyFrameMixedFragmentDirectionPolynomial, map_sum, map_mul, eval_C, F]
  rw [funext hDef]
  have hCont (j : FragmentChargeIndex m ν side n) : ContDiff ℝ 2 (F j) :=
    contDiff_const.mul (contDiff_eval_integratedCoulombDirectionPolynomial _ _ _ _)
  have hOne (j : FragmentChargeIndex m ν side n) : (spatialHessianMatrix (F j) e).trace = 0 := by
    obtain ⟨ha, hW⟩ := mixedDensity_weight m ν side Z u α z hn hnN hu j
    dsimp only [F]
    rw [trace_spatialHessianMatrix_const_mul (contDiff_eval_integratedCoulombDirectionPolynomial _ _ _ _).contDiffAt,
      trace_eval_integratedCoulombDirectionPolynomial volume (fun p => x p j) (fun p => (f p : ℂ)) k e ha
        (Complex.continuous_ofReal.measurable.comp (measurable_mixedDensity u α z))
        (by simpa only [Complex.norm_real] using hW), mul_zero]
  have hSum (T : Finset (FragmentChargeIndex m ν side n)) :
      (spatialHessianMatrix (fun y => ∑ j ∈ T, F j y) e).trace = 0 := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [spatialHessianMatrix, Matrix.trace]
    | insert j T hj hT =>
      simp only [Finset.sum_insert hj]
      rw [trace_spatialHessianMatrix_add (hCont j).contDiffAt
        (ContDiffAt.sum fun v _ => (hCont v).contDiffAt), hOne, hT, add_zero]
  exact hSum Finset.univ

include hn hnN hu in
theorem eval_complexified_bodyFrameMixedFragmentDirectionPolynomial_on_cone
    (k : Fin 6) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    ((P k).map Complex.ofRealHom).eval e = coulombNullConeFactor k *
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e k.val := by
  have hf := measurable_mixedDensity u α z
  let E := ∑ i, ‖e i‖
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hAxial : Continuous (complexCoulombAxial e) :=
    continuous_finset_sum _ fun i _ => continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
  have hBound (a : Spatial) : ‖complexCoulombAxial e a‖ ≤ E * ‖a‖ := by
    calc
      _ ≤ ∑ i, ‖e i * (a i : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖e i‖ * ‖a‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le a i) (norm_nonneg _)
      _ = _ := Finset.sum_mul .. |>.symm
  have hInt (j : FragmentChargeIndex m ν side n) :
      Integrable (fun p => (f p : ℂ) * complexCoulombAxial e (x p j) ^ k.val) := by
    obtain ⟨ha, hW⟩ := mixedDensity_weight m ν side Z u α z hn hnN hu j
    apply (hW.const_mul (E ^ k.val)).mono' (((Complex.continuous_ofReal.measurable.comp hf).mul
      ((hAxial.measurable.comp ha).pow_const _)).aestronglyMeasurable)
    exact ae_of_all _ fun p => by
      change ‖(f p : ℂ) * complexCoulombAxial e (x p j) ^ k.val‖ ≤ E ^ k.val *
        (‖f p‖ * (1 + ‖x p j‖) ^ 5)
      rw [norm_mul, Complex.norm_real, norm_pow]
      have hL : ‖x p j‖ ^ k.val ≤ (1 + ‖x p j‖) ^ 5 :=
        (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_of_lt_succ k.isLt))
      calc
        _ ≤ ‖f p‖ * (E * ‖x p j‖) ^ k.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hBound _) _) (norm_nonneg _)
        _ ≤ _ := by rw [mul_pow, mul_left_comm]; gcongr
  have hOne (j : FragmentChargeIndex m ν side n) :=
    eval_complexified_integrated_of_real_on_cone volume (fun p => x p j) f
      (mixedDensity_weight m ν side Z u α z hn hnN hu j).1 hf
      (mixedDensity_weight m ν side Z u α z hn hnN hu j).2 k e he
  rw [bodyFrameComplexAxialMixedMoment_eq_density_integral m ν side Z _ hn hnN u hu α z]
  simp only [bodyFrameMixedFragmentDirectionPolynomial, map_sum, map_mul, MvPolynomial.map_C,
    Complex.ofRealHom_eq_coe, eval_C, hOne, bodyFrameComplexAxialChargeMoment,
    complexCoulombChargeMoment, LinearIsometryEquiv.coe_refl, id_eq, Finset.mul_sum,
    mul_left_comm ((f _) : ℂ) ((q _) : ℂ)]
  rw [integral_finset_sum _ (fun j _ => (hInt j).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

include hn hnN hu in
/-- Vanishing of the mixed axial moment on the cone is equivalent to
vanishing of the whole real harmonic charge polynomial. -/
theorem bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone (k : Fin 6) :
    P k = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e k.val = 0 := by
  let Q := (P k).map Complex.ofRealHom
  have hEval := eval_complexified_bodyFrameMixedFragmentDirectionPolynomial_on_cone m ν side Z u α z hn hnN hu k
  constructor
  · intro hp e he
    have hh := hEval e he
    rw [hp, map_zero, map_zero, eq_comm, mul_eq_zero] at hh
    exact hh.resolve_left (coulombNullConeFactor_ne_zero k)
  · intro h
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [map_zero]
    change Q = 0
    by_contra hQ
    obtain ⟨e, he, heQ⟩ := exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic
      ((bodyFrameMixedFragmentDirectionPolynomial_isHomogeneous m ν side Z u α z k).map Complex.ofRealHom)
      (complexSpatialPolynomialLaplacian_eq_zero_of_trace (P k)
        (trace_bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z hn hnN hu k)) hQ
    exact heQ ((hEval e he).trans (by rw [h e he, mul_zero]))

include hn hnN hu in
theorem bodyFrameMixedChargeHexadecapolarPolynomial_eq_zero_iff_axial_on_cone :
    mixedChargeHexadecapolarPolynomial volume q x f = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 4 = 0 := by
  have hIff : (P (4 : Fin 6)) = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 4 = 0 :=
    bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone m ν side Z u α z hn hnN hu (4 : Fin 6)
  rw [← hIff]
  have hEval (e : Spatial) : (P (4 : Fin 6)).eval (fun i => e i) =
      mixedChargeHexadecapolarPolynomial volume q x f e :=
    eval_bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z hn hnN hu 4 e
  constructor
  · intro h
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    exact (hEval (WithLp.toLp 2 v)).trans (congrFun h (WithLp.toLp 2 v))
  · intro h
    funext e
    rw [← hEval, h, map_zero]
    rfl

include hn hnN hu in
theorem bodyFrameMixedChargeHexadecapolarPolynomial_ne_zero_of_axial
    (h : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 4 ≠ 0) :
    mixedChargeHexadecapolarPolynomial volume q x f ≠ 0 := by
  obtain ⟨e, he, h₀⟩ := h
  intro hZero
  exact h₀ ((bodyFrameMixedChargeHexadecapolarPolynomial_eq_zero_iff_axial_on_cone
    m ν side Z u α z hn hnN hu).mp hZero e he)

include hn hnN hu in
/-- The rank-one axial test detects exactly the physical mean dipole. -/
theorem bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone :
    (∫ p, f p • bodyFrameChargeDipole m ν side Z p) = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0 := by
  let D (p : Positions n) := f p • bodyFrameChargeDipole m ν side Z p
  have hInt : Integrable D := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν side Z n
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hn hnN u hu z α _ hCont hB 1 hGrowth
  have hEval (e : Spatial) : (P (1 : Fin 6)).eval (fun i => e i) = -⟪e, ∫ p, D p⟫_ℝ := by
    rw [eval_bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z hn hnN hu]
    change _ = -(innerSL ℝ e) (∫ p, D p)
    rw [← (innerSL ℝ e).integral_comp_comm hInt, ← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by
      have h (a : Spatial) : coulombDirectionReal a 1 e = -⟪e, a⟫_ℝ := by
        change (-1 : ℝ) * ⟪a, e⟫_ℝ = _
        rw [neg_one_mul, real_inner_comm]
      simp only [D, h, bodyFrameChargeDipole, chargeDipole, innerSL_apply, real_inner_smul_right,
        inner_sum, mul_neg, Finset.sum_neg_distrib]
  have hIff : P (1 : Fin 6) = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0 :=
    bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone m ν side Z u α z hn hnN hu 1
  rw [← hIff]
  constructor
  · intro h
    have hD : (∫ p, D p) = 0 := h
    apply MvPolynomial.funext
    intro e
    rw [map_zero]
    simpa only [hD, PiLp.toLp_apply, inner_zero_right, neg_zero] using hEval (WithLp.toLp 2 e)
  · intro h
    have hNorm := hEval (∫ p, D p)
    rw [h, map_zero, real_inner_self_eq_norm_sq] at hNorm
    have hZero : ‖∫ p, D p‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero hZero)

include hn hnN hu in
theorem bodyFrameMixedMeanDipole_ne_zero_of_axial
    (h : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 ≠ 0) :
    (∫ p, f p • bodyFrameChargeDipole m ν side Z p) ≠ 0 := by
  obtain ⟨e, he, h₀⟩ := h
  exact fun hz => h₀ ((bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone
    m ν side Z u α z hn hnN hu).mp hz e he)

open private trace_spatialOuter_mul from Isomerization.CoulombQuadrupoleTrace in
private theorem sum_coulombDirectionReal_two {l : Type*} [Fintype l]
    (charges : l → ℝ) (locations : l → Spatial) (e : Spatial) :
    (∑ j, charges j * coulombDirectionReal (locations j) 2 e) =
      (3 / 2 : ℝ) * (chargeQuadrupoleTensor charges locations * spatialOuter e e).trace := by
  have hCoef (a : Spatial) : coulombDirectionReal a 2 e =
      (3 / 2 : ℝ) * ⟪a, e⟫_ℝ ^ 2 - (1 / 2) * ‖a‖ ^ 2 * ‖e‖ ^ 2 := by
    change (3 / 2 : ℝ) * ⟪a, e⟫_ℝ ^ 2 + (-1 / 2) * (‖a‖ ^ 2 * ‖e‖ ^ 2) = _
    ring
  calc
    _ = (3 / 2) * (∑ j, charges j * ⟪locations j, e⟫_ℝ ^ 2) -
          (1 / 2) * (∑ j, charges j * ‖locations j‖ ^ 2) * ‖e‖ ^ 2 := by
      simp only [hCoef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [chargeQuadrupoleTensor, sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, one_mul, trace_spatialOuter_mul, trace_spatialOuter,
        real_inner_self_eq_norm_sq, ← pow_two]
      ring

include hn hnN hu in
private theorem eval_bodyFrameMixedFragmentDirectionPolynomial_two (e : Spatial) :
    (P (2 : Fin 6)).eval (fun i => e i) = (3 / 2 : ℝ) *
      ((∫ p, f p • bodyFrameChargeQuadrupole m ν side Z p) * spatialOuter e e).trace := by
  let T (p : Positions n) := f p • bodyFrameChargeQuadrupole m ν side Z p
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    ((Matrix.traceLinearMap (Fin 3) ℝ ℝ).comp (LinearMap.mulRight ℝ (spatialOuter e e))).toContinuousLinearMap
  have hI : Integrable T := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z n
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hn hnN u hu z α _ hCont hB 2 hGrowth
  change _ = (3 / 2 : ℝ) * L (∫ p, T p)
  rw [eval_bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z hn hnN hu,
    ← L.integral_comp_comm hI, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change f p * (∑ j, q j * coulombDirectionReal (x p j) 2 e) =
      (3 / 2 : ℝ) * ((f p • chargeQuadrupoleTensor q (x p)) * spatialOuter e e).trace
    rw [sum_coulombDirectionReal_two, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring

include hn hnN hu in
/-- Vanishing of the rank-two axial moment implies that the physical mean
traceless quadrupole is zero. -/
theorem bodyFrameMixedMeanQuadrupole_eq_zero_of_axial_on_cone
    (h : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 = 0) :
    (∫ p, f p • bodyFrameChargeQuadrupole m ν side Z p) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := ∫ p, f p • bodyFrameChargeQuadrupole m ν side Z p
  have hSym : Mᵀ = M := (mixedBodyFrameChargeQuadrupole_transpose_trace m ν side Z hn hnN u hu z α).1
  have hIff : P (2 : Fin 6) = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 = 0 :=
    bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone m ν side Z u α z hn hnN hu 2
  have hZero := hIff.mpr h
  have hTest (e : Spatial) : (M * spatialOuter e e).trace = 0 := by
    have hEval := eval_bodyFrameMixedFragmentDirectionPolynomial_two m ν side Z u α z hn hnN hu e
    rw [hZero, map_zero] at hEval
    change 0 = (3 / 2 : ℝ) * (M * spatialOuter e e).trace at hEval
    linarith only [hEval]
  let b (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have hSingle (i j : Fin 3) : spatialOuter (b i) (b j) = Matrix.single i j 1 := by
    ext r s
    change (b i) r * (b j) s = _
    by_cases hr : r = i
    · subst r
      by_cases hs : s = j
      · subst s
        simp [b, EuclideanSpace.single_apply, Matrix.single]
      · simp [b, EuclideanSpace.single_apply, Matrix.single, hs, Ne.symm hs]
    · simp [b, EuclideanSpace.single_apply, Matrix.single, hr, Ne.symm hr]
  have hTraceSingle (i j : Fin 3) : (M * Matrix.single i j 1).trace = M j i := by
    rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  have hDiag (i : Fin 3) : M i i = 0 := by
    simpa only [hSingle, hTraceSingle] using hTest (b i)
  change M = 0
  ext i j
  change M i j = 0
  have hAdd : spatialOuter (b i + b j) (b i + b j) =
      spatialOuter (b i) (b i) + spatialOuter (b i) (b j) +
        (spatialOuter (b j) (b i) + spatialOuter (b j) (b j)) := by
    simp only [spatialOuter, WithLp.ofLp_add, Matrix.add_vecMulVec, Matrix.vecMulVec_add]
    ac_rfl
  have hh := hTest (b i + b j)
  simp only [hAdd, hSingle, mul_add, Matrix.trace_add, hTraceSingle, hDiag, zero_add, add_zero] at hh
  have hS : M j i = M i j := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hSym
  linarith

include hn hnN hu in
/-- A nonzero rank-two axial moment certifies a nonzero physical mean
traceless quadrupole. -/
theorem bodyFrameMixedMeanQuadrupole_ne_zero_of_axial
    (h : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 2 ≠ 0) :
    (∫ p, f p • bodyFrameChargeQuadrupole m ν side Z p) ≠ 0 := by
  obtain ⟨e, he, hNonzero⟩ := h
  intro hMean
  have hZero : P (2 : Fin 6) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    have hEval := eval_bodyFrameMixedFragmentDirectionPolynomial_two m ν side Z u α z hn hnN hu (WithLp.toLp 2 v)
    rwa [hMean, zero_mul, Matrix.trace_zero, mul_zero] at hEval
  exact hNonzero ((bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone
    m ν side Z u α z hn hnN hu (2 : Fin 6)).mp hZero e he)

private theorem spatialCubic_polynomial_eq_sum (A : SpatialSymmetricCubic) (e : Spatial) :
    A.polynomial e = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A.slice i j k * (e i * e j * e k) := by
  have hSlice (i : Fin 3) : A.slicePolynomial i e =
      ∑ j : Fin 3, ∑ k : Fin 3, A.slice i j k * (e j * e k) := by
    simp only [SpatialSymmetricCubic.slicePolynomial, spatialQuadratic, Fin.sum_univ_three,
      A.slice_symm i 1 0, A.slice_symm i 2 0, A.slice_symm i 2 1]
    ring
  simp only [SpatialSymmetricCubic.polynomial, hSlice, Fin.sum_univ_three]
  ring

include hn hnN hu in
private theorem eval_bodyFrameMixedFragmentDirectionPolynomial_three (e : Spatial) :
    (P (3 : Fin 6)).eval (fun i => e i) =
      -(mixedSpatialSymmetricCubic volume f (fun p => chargeOctupoleTensor q (x p))).polynomial e := by
  let A (p : Positions n) := chargeOctupoleTensor q (x p)
  let M := mixedSpatialSymmetricCubic volume f A
  have hRank (p : Positions n) : ∑ j, q j * coulombDirectionReal (x p j) 3 e = -(A p).polynomial e := by
    change _ = -(chargeOctupoleTensor q (x p)).polynomial e
    rw [chargeOctupoleTensor_polynomial, chargeOctupolarPolynomial, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_neg]
    congr 1
    change (-5 / 2 : ℝ) * ⟪x p j, e⟫_ℝ ^ 3 + (3 / 2) *
      (⟪x p j, e⟫_ℝ * (‖x p j‖ ^ 2 * ‖e‖ ^ 2)) = -rankOneOctupolePolynomial (x p j) e
    unfold rankOneOctupolePolynomial
    ring
  have hInt (i j k : Fin 3) : Integrable (fun p => f p * (A p).slice i j k * (e i * e j * e k)) :=
    (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν side Z hn hnN u hu z α i j k).mul_const _
  have hMean : M.polynomial e = ∫ p, f p * (A p).polynomial e := by
    simp only [spatialCubic_polynomial_eq_sum, M, slice_mixedSpatialSymmetricCubic, Finset.mul_sum]
    simp_rw [← integral_mul_const]
    simp_rw [← mul_assoc (f _) ((A _).slice _ _ _)]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun k _ => hInt i j k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hInt i j k)]
    exact Finset.sum_congr rfl fun j _ => (integral_finset_sum _ fun k _ => hInt i j k).symm
  change _ = -M.polynomial e
  rw [eval_bodyFrameMixedFragmentDirectionPolynomial m ν side Z u α z hn hnN hu]
  simp_rw [hRank, mul_neg, integral_neg, ← hMean]

include hn hnN hu in
/-- Vanishing of the rank-three axial moment eliminates the complete
physical mean cubic used in the fourth-rank–dipole factorization. -/
theorem bodyFrameMixedMeanOctupole_eq_zero_of_axial_on_cone
    (h : ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 3 = 0) :
    (mixedSpatialSymmetricCubic volume f (fun p => chargeOctupoleTensor q (x p))).polynomial = 0 := by
  have hIff : P (3 : Fin 6) = 0 ↔ ∀ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 3 = 0 :=
    bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone m ν side Z u α z hn hnN hu 3
  have hZero := hIff.mpr h
  funext e
  have hEval := eval_bodyFrameMixedFragmentDirectionPolynomial_three m ν side Z u α z hn hnN hu e
  rw [hZero, map_zero] at hEval
  exact neg_eq_zero.mp hEval.symm

include hn hnN hu in
/-- A nonzero rank-three axial moment certifies a nonzero slice of the exact
physical mean symmetric cubic. -/
theorem bodyFrameMixedMeanOctupole_nonzero_of_axial
    (h : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u α z e 3 ≠ 0) :
    (mixedSpatialSymmetricCubic volume f (fun p => chargeOctupoleTensor q (x p))).Nonzero := by
  obtain ⟨e, he, hNonzero⟩ := h
  unfold SpatialSymmetricCubic.Nonzero
  by_contra! hSlices
  have hSlices' (i : Fin 3) : (mixedSpatialSymmetricCubic volume f
      (fun p => chargeOctupoleTensor q (x p))).slice i = 0 := hSlices i
  have hZero : P (3 : Fin 6) = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    have hEval := eval_bodyFrameMixedFragmentDirectionPolynomial_three m ν side Z u α z hn hnN hu (WithLp.toLp 2 v)
    simpa only [PiLp.toLp_apply, spatialCubic_polynomial_eq_sum, hSlices', Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, neg_zero] using hEval
  exact hNonzero ((bodyFrameMixedFragmentDirectionPolynomial_eq_zero_iff_axial_on_cone
    m ν side Z u α z hn hnN hu (3 : Fin 6)).mp hZero e he)

end Fragment

end Isomerization
