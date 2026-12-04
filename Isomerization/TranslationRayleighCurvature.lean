import Isomerization.TranslationRayleighSecondVariation

open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

/-- The normalized two-state formula is exactly the Rayleigh quotient
for a Hermitian form. The physical mass is measured by the embedding
and may differ from the norm of the form domain. -/
theorem normalizedTranslationRayleigh_eq_form
    {V G H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : G →L[ℂ] H) (Q : V → G →SL[starRingEnd ℂ] G →L[ℂ] ℂ)
    (hHerm : ∀ y u v, conj (Q y u v) = Q y v u) (u w : G)
    (hu : ‖J u‖ = 1) (hOrth : inner ℂ (J u) (J w) = 0)
    (L : V →L[ℝ] ℝ) (y : V) :
    let v := u + (L y : ℂ) • w
    (Q y v v).re / ‖J v‖ ^ 2 =
      normalizedTranslationRayleigh (fun x => (Q x u u).re) (fun x => (Q x w u).re)
        (fun x => (Q x w w).re) L (‖J w‖ ^ 2) y := by
  intro v
  let t := L y
  have hOrth' : inner ℂ (J u) ((t : ℂ) • J w) = 0 := by
    rw [inner_smul_right, hOrth, mul_zero]
  have hMass : ‖J v‖ ^ 2 = 1 + ‖J w‖ ^ 2 * t ^ 2 := by
    change ‖J (u + (t : ℂ) • w)‖ ^ 2 = _
    have hSum : ‖J u + (t : ℂ) • J w‖ ^ 2 = ‖J u‖ ^ 2 + ‖(t : ℂ) • J w‖ ^ 2 := by
      simpa only [← pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOrth'
    rw [map_add, map_smul, hSum,
      hu, one_pow, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm (t ^ 2)]
  have hReal : (Q y u w).re = (Q y w u).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (hHerm y u w)
  have hNumerator : (Q y v v).re =
      (Q y u u).re + 2 * t * (Q y w u).re + t ^ 2 * (Q y w w).re := by
    change (Q y (u + (t : ℂ) • w) (u + (t : ℂ) • w)).re = _
    simp only [map_add, ContinuousLinearMap.add_apply, map_smulₛₗ,
      ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_ofReal, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hReal]
    ring
  rw [hNumerator, hMass]
  rfl

/-- Quantitative choice of the linear trial-state correction. A radial
mixed derivative of size at least `η s` and bounded excitation energy
turn the frozen trace estimate into a strictly negative trace of size
`s²`. In the molecular estimate `s = r⁻ᵏ`. -/
theorem trace_normalizedTranslationRayleigh_le_neg
    {ι : Type*} [Fintype ι] {a b c : EuclideanSpace ℝ ι → ℝ}
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) (hc : ContDiffAt ℝ 2 c 0)
    (e : EuclideanSpace ℝ ι) (he : ‖e‖ = 1) {mass η K s : ℝ}
    (hm : 0 ≤ mass) (hη : 0 < η) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hForce : η * s ≤ fderiv ℝ b 0 e) (hDefect : c 0 - mass * a 0 ≤ K) :
    let mix := η / (K + 1)
    let B := EuclideanSpace.basisFun ι ℝ
    (∑ i, fderiv ℝ (fderiv ℝ a) 0 (B i) (B i)) ≤ mix * η * s ^ 2 →
    let L := (-(mix * s)) • innerSL ℝ e
    let J := normalizedTranslationRayleigh a b c L mass
    (∑ i, fderiv ℝ (fderiv ℝ J) 0 (B i) (B i)) ≤ -(mix * η * s ^ 2) := by
  intro mix B hFrozen L J
  have hDen : 0 < K + 1 := by linarith only [hK]
  have hMix : 0 < mix := div_pos hη hDen
  have hMixK : mix * K ≤ η := by
    calc
      _ ≤ mix * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hMix.le
      _ = η := div_mul_cancel₀ η hDen.ne'
  have hAmplitude : 0 ≤ mix * s := mul_nonneg hMix.le hs
  have hCross := mul_le_mul_of_nonneg_left hForce hAmplitude
  have hCost := mul_le_mul_of_nonneg_left hDefect (sq_nonneg (mix * s))
  have hPenalty := mul_le_mul_of_nonneg_left hMixK (mul_nonneg hMix.le (sq_nonneg s))
  rw [trace_normalizedTranslationRayleigh_zero ha hb hc e he (mix * s) hm]
  nlinarith only [hFrozen, hCross, hCost, hPenalty]

/-- At least one unit basis direction has curvature at most the average trace. -/
theorem exists_unit_curvature_le_of_trace {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) {bound : ℝ}
    (hTrace : (∑ i, H (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i)) ≤ bound) :
    ∃ u, ‖u‖ = 1 ∧ H u u ≤ bound / (Fintype.card ι : ℝ) := by
  classical
  let b := EuclideanSpace.basisFun ι ℝ
  let avg := bound / (Fintype.card ι : ℝ)
  by_contra! h
  have hSum : (∑ _i : ι, avg) < ∑ i, H (b i) (b i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h (b i) (b.norm_eq_one i)
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hAvg : (∑ _i : ι, avg) = bound := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (Fintype.card ι : ℝ) * (bound / (Fintype.card ι : ℝ)) = bound
    rw [mul_comm]
    exact div_mul_cancel₀ bound hc
  rw [hAvg] at hSum
  exact hTrace.not_gt hSum

end Isomerization
