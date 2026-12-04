import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.AngularSO3ZeroMeasure
import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.SpatialSO3AttractiveFrames

open MeasureTheory Metric MvPolynomial Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem continuous_rotatedPoint (x : Spatial) :
    Continuous (fun U : SpatialSO3 => U.toIsometry x) := by
  have hPair : Continuous (fun U : SpatialSO3 => (U, x)) :=
    continuous_id.prodMk continuous_const
  change Continuous ((fun p : SpatialSO3 × Spatial => p.1.toIsometry p.2) ∘
    (fun U : SpatialSO3 => (U, x)))
  exact SpatialSO3.continuous_action.comp hPair

open private groundFrameDisplacement groundFrameOverlap groundFrameChargeProduct
  continuous_groundFrameDisplacement measurable_groundFrameOverlap integrable_groundFrameDisplacementMoment
  bodyFrameGroundCoulombDirection_eq_sum from Isomerization.GroundExteriorCoulombHarmonic in
open private continuous_coulombMultipoleCoeff_displacement coulombMultipoleCoeff_smul_displacement
  from Isomerization.GroundMixedCoefficientProductIntegral in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 13000000 in
/-- The actual permanent Rayleigh coefficient of a fixed ground tensor
is continuous in the two independent proper fragment rotations. -/
theorem continuous_bodyFrameMultipoleMatrixCoefficient_real_rotations
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    Continuous (fun U : SpatialSO3 × SpatialSO3 => (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry Z₂) S
      (fun i => rotateClosedForm S.card U.1.toIsometry (u i))
      (fun i => rotateClosedForm (n - S.card) U.2.toIsometry (v i)) z z' e k).re) := by
  classical
  letI : SecondCountableTopology SpatialSO3 := SpatialSO3.secondCountableTopology_spatialSO3
  let Pos := Positions S.card × Positions (n - S.card)
  let Frames := SpatialSO3 × SpatialSO3
  let disp (U V : Spatial ≃ₗᵢ[ℝ] Spatial) := groundFrameDisplacement m ν Z₁ Z₂ S U V
  let ov (s : Spins n) := groundFrameOverlap S u v z z' s
  let f (s : Spins n) (i : FragmentChargeIndex m ν false S.card)
      (j : FragmentChargeIndex m ν true (n - S.card)) (U : Frames) (p : Pos) : ℂ :=
    (coulombMultipoleCoeff e (disp U.1.toIsometry U.2.toIsometry i j p) k : ℂ) * ov s p
  have hEq (U : Frames) :
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry Z₂) S
        (fun i => rotateClosedForm S.card U.1.toIsometry (u i))
        (fun i => rotateClosedForm (n - S.card) U.2.toIsometry (v i)) z z' e k).re =
      ∑ s, ∑ i, ∑ j, groundFrameChargeProduct m ν S i j * (∫ p, f s i j U p).re := by
    rw [← bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry
      u v z z' h₁ h₂ hNe₁ hNe₂ hu hv k e he, bodyFrameGroundCoulombDirection_eq_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eval_integratedCoulombDirectionPolynomial _ _ _ k e
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry i j).measurable
      (measurable_groundFrameOverlap S u v z z' s)
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry u v z z'
        h₁ h₂ hNe₁ hNe₂ hu hv i j s)]
    simp only [coulombDirectionReal_of_unit _ _ he, f, disp, ov]
    rfl
  simp_rw [hEq]
  refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => continuous_const.mul (Complex.continuous_re.comp ?_)
  have hCont := continuous_coulombMultipoleCoeff_displacement e k
  obtain ⟨C, hC, hCb⟩ := norm_le_pow_of_continuous_positivelyHomogeneous
    _ k.val hCont (fun c x hc => coulombMultipoleCoeff_smul_displacement e x k c hc)
  let P (p : Pos) := 1 + ‖disp 1 1 i j p‖
  let Q (p : Pos) := 1 + ‖disp (LinearIsometryEquiv.neg ℝ) 1 i j p‖
  let bound (p : Pos) := (C * 2 ^ (5 : ℕ)) * (‖ov s p‖ * P p ^ 5 + ‖ov s p‖ * Q p ^ 5)
  have hBoundInt : Integrable bound :=
    ((integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S 1 1 u v z z'
      h₁ h₂ hNe₁ hNe₂ hu hv i j s).add
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S (LinearIsometryEquiv.neg ℝ) 1 u v z z'
        h₁ h₂ hNe₁ hNe₂ hu hv i j s)).const_mul _
  apply continuous_of_dominated (bound := bound) _ _ hBoundInt _
  · intro U
    exact ((Complex.continuous_ofReal.comp (hCont.comp
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U.1.toIsometry U.2.toIsometry i j))).measurable.mul
      (measurable_groundFrameOverlap S u v z z' s)).aestronglyMeasurable
  · intro U
    filter_upwards with p
    let x := bodyFrameChargePosition m ν false Z₁ p.1 i
    let y := bodyFrameChargePosition m ν true Z₂ p.2 j
    have hd (V W : Spatial ≃ₗᵢ[ℝ] Spatial) : disp V W i j p = W y - V x := rfl
    have hw : ‖disp U.1.toIsometry U.2.toIsometry i j p‖ ≤ ‖x‖ + ‖y‖ := by
      rw [hd]
      simpa only [LinearIsometryEquiv.norm_map, add_comm] using
        norm_sub_le (U.2.toIsometry y) (U.1.toIsometry x)
    have hx : 2 * ‖x‖ ≤ ‖y + x‖ + ‖y - x‖ := by
      have h := norm_sub_le (y + x) (y - x)
      rw [show y + x - (y - x) = (2 : ℝ) • x by simp only [two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
      exact h
    have hy : 2 * ‖y‖ ≤ ‖y + x‖ + ‖y - x‖ := by
      have h := norm_add_le (y + x) (y - x)
      rw [show y + x + (y - x) = (2 : ℝ) • y by simp only [two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at h
      exact h
    have hP : P p = 1 + ‖y - x‖ := rfl
    have hQ : Q p = 1 + ‖y + x‖ := by
      simp only [Q, hd, LinearIsometryEquiv.coe_neg, sub_neg_eq_add]
      rfl
    have hMax : ‖disp U.1.toIsometry U.2.toIsometry i j p‖ ≤ 2 * max (P p) (Q p) := by
      calc
        _ ≤ P p + Q p := by rw [hP, hQ]; linarith only [hw, hx, hy]
        _ ≤ _ := by linarith only [le_max_left (P p) (Q p), le_max_right (P p) (Q p)]
    have hOne : 1 ≤ 2 * max (P p) (Q p) := by
      have hp : 1 ≤ P p := le_add_of_nonneg_right (norm_nonneg _)
      linarith only [hp, le_max_left (P p) (Q p)]
    have hPow : ‖disp U.1.toIsometry U.2.toIsometry i j p‖ ^ k.val ≤ (2 * max (P p) (Q p)) ^ (5 : ℕ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hMax _).trans (pow_le_pow_right₀ hOne (by omega))
    have hMaxPow : max (P p) (Q p) ^ (5 : ℕ) ≤ P p ^ 5 + Q p ^ 5 := by
      rcases le_total (P p) (Q p) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by rw [hP]; positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by rw [hQ]; positivity)
    change ‖(coulombMultipoleCoeff e (disp U.1.toIsometry U.2.toIsometry i j p) k : ℂ) * ov s p‖ ≤ bound p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ C * ‖disp U.1.toIsometry U.2.toIsometry i j p‖ ^ k.val * ‖ov s p‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hCb (disp U.1.toIsometry U.2.toIsometry i j p)) (norm_nonneg _)
      _ ≤ C * (2 * max (P p) (Q p)) ^ (5 : ℕ) * ‖ov s p‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (norm_nonneg _)
      _ ≤ C * 2 ^ (5 : ℕ) * (P p ^ 5 + Q p ^ 5) * ‖ov s p‖ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hMaxPow (by positivity : 0 ≤ C * 2 ^ (5 : ℕ))) (norm_nonneg (ov s p))
      _ = bound p := by dsimp only [bound]; ring
  · filter_upwards with p
    let x := bodyFrameChargePosition m ν false Z₁ p.1 i
    let y := bodyFrameChargePosition m ν true Z₂ p.2 j
    have hx : Continuous (fun U : Frames => U.1.toIsometry x) :=
      (continuous_rotatedPoint x).comp (continuous_fst : Continuous (Prod.fst : Frames → SpatialSO3))
    have hy : Continuous (fun U : Frames => U.2.toIsometry y) :=
      (continuous_rotatedPoint y).comp (continuous_snd : Continuous (Prod.snd : Frames → SpatialSO3))
    change Continuous (fun U : Frames => (coulombMultipoleCoeff e (U.2.toIsometry y - U.1.toIsometry x) k : ℂ) * ov s p)
    exact (Complex.continuous_ofReal.comp (hCont.comp (hy.sub hx))).mul continuous_const

end Isomerization
