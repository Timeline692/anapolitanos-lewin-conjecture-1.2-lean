import Isomerization.PhysicalOverlapClosedGraph
import Isomerization.CoreTranslationBound

open Filter Function MeasureTheory Metric Set
open scoped ContDiff BigOperators NNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def overlapTranslateComponent (h : Positions n) : SpinorL2 n →ₗᵢ[ℂ] SpinorL2 n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Positions n => x + h) (measurePreserving_add_right volume h)

private theorem overlapTranslateComponent_difference_ae (h : Positions n) (f : SpinorL2 n) :
    ((overlapTranslateComponent h f - f : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume]
      fun x => f (x + h) - f x := by
  filter_upwards [Lp.coeFn_sub (overlapTranslateComponent h f) f,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)] with x hx hy
  change overlapTranslateComponent h f x = f (x + h) at hy
  rw [hx, Pi.sub_apply, hy]

private theorem integral_overlapTranslateComponent_difference (h : Positions n) (f : SpinorL2 n) :
    (∫ x, ‖f (x + h) - f x‖ ^ 2) = ‖overlapTranslateComponent h f - f‖ ^ 2 := by
  rw [spinorL2_norm_sq_eq_integral]
  exact integral_congr_ae ((overlapTranslateComponent_difference_ae h f).symm.mono
    fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he)

set_option maxHeartbeats 1150000 in
/-- The elementary translation estimate extends from the smooth core to
each physical spin component of the completed Sobolev graph. -/
theorem integral_norm_sub_add_sq_le_closed_massEntry (u : sobolevGraphClosure n)
    (s : Spins n) (h : Positions n) :
    (∫ x, ‖u.val (s, none) (x + h) - u.val (s, none) x‖ ^ 2) ≤
      ((n : ℝ) * ‖h‖ ^ 2) * ∑ i, ∑ j : Fin 3, ‖u.val (s, some (i, j))‖ ^ 2 := by
  let P (w : sobolevGraphClosure n) :=
    ‖overlapTranslateComponent h (w.val (s, none)) - w.val (s, none)‖ ^ 2 ≤
      ((n : ℝ) * ‖h‖ ^ 2) * ∑ i, ∑ j : Fin 3, ‖w.val (s, some (i, j))‖ ^ 2
  have hEval (a : JetIndex n) : Continuous (fun w : sobolevGraphClosure n => w.val a) :=
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) a).comp continuous_subtype_val
  have hClosed : IsClosed {w : sobolevGraphClosure n | P w} :=
    isClosed_le
      ((((overlapTranslateComponent h).continuous.comp (hEval (s, none))).sub (hEval (s, none))).norm.pow 2)
      (continuous_const.mul (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ => (hEval (s, some (i, j))).norm.pow 2))
  rw [integral_overlapTranslateComponent_difference]
  refine (formCoreToClosure_denseRange n).induction_on (p := P) u hClosed fun ψ => ?_
  change ‖overlapTranslateComponent h (formCoreGraph n ψ (s, none)) - formCoreGraph n ψ (s, none)‖ ^ 2 ≤
    ((n : ℝ) * ‖h‖ ^ 2) * ∑ i, ∑ j : Fin 3, ‖formCoreGraph n ψ (s, some (i, j))‖ ^ 2
  rw [← integral_overlapTranslateComponent_difference]
  have hMass :
      (∫ x, ‖formCoreGraph n ψ (s, none) (x + h) - formCoreGraph n ψ (s, none) x‖ ^ 2) =
        ∫ x, ‖ψ.val s (x + h) - ψ.val s x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae (formCoreGraph_massEntry ψ s),
      formCoreGraph_massEntry ψ s] with x hx hy
    change formCoreGraph n ψ (s, none) (x + h) = ψ.val s (x + h) at hx
    rw [hx, hy]
  have hJet (i : Fin n) (j : Fin 3) :
      (∫ x, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i j)‖ ^ 2) =
        ‖formCoreGraph n ψ (s, some (i, j))‖ ^ 2 := by
    rw [spinorL2_norm_sq_eq_integral]
    exact integral_congr_ae ((formCoreGraph_derivativeEntry ψ s i j).symm.mono
      fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hIntegrable (i : Fin n) (j : Fin 3) :
      Integrable (fun x => ‖fderiv ℝ (ψ.val s) x (coordinateDirection i j)‖ ^ 2) :=
    (spinorL2_integrable_norm_sq (formCoreGraph n ψ (s, some (i, j)))).congr
      ((formCoreGraph_derivativeEntry ψ s i j).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hBound := integral_norm_sub_add_sq_le (ψ.val s) (ψ.property.2 s).1 (ψ.property.2 s).2 h
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hIntegrable i j)] at hBound
  simp_rw [integral_finset_sum _ (fun j _ => hIntegrable _ j), hJet] at hBound
  rwa [hMass]

private theorem spinMassAmplitude_eq_spatial_norm (ψ : Spinor n) (x : Positions n) :
    spinMassAmplitude ψ x = ‖(WithLp.toLp 2 (fun s => ψ s x) : PiLp 2 (fun _ : Spins n => ℂ))‖ := by
  let V : PiLp 2 (fun _ : Spins n => ℂ) := WithLp.toLp 2 fun s => ψ s x
  change Real.sqrt (∑ s, ‖ψ s x‖ ^ 2) = ‖V‖
  rw [← Real.sqrt_sq (norm_nonneg V), PiLp.norm_sq_eq_of_L2]
  rfl

private theorem spinMassAmplitude_difference_sq_le (ψ : Spinor n) (x z : Positions n) :
    (spinMassAmplitude ψ z - spinMassAmplitude ψ x) ^ 2 ≤
      ∑ s, ‖ψ s z - ψ s x‖ ^ 2 := by
  let X : PiLp 2 (fun _ : Spins n => ℂ) := WithLp.toLp 2 fun s => ψ s x
  let Z : PiLp 2 (fun _ : Spins n => ℂ) := WithLp.toLp 2 fun s => ψ s z
  rw [spinMassAmplitude_eq_spatial_norm, spinMassAmplitude_eq_spatial_norm]
  change (‖Z‖ - ‖X‖) ^ 2 ≤ ∑ s, ‖(Z - X) s‖ ^ 2
  rw [← PiLp.norm_sq_eq_of_L2, ← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (abs_norm_sub_norm_le Z X)

private theorem closed_jet_mass_kinetic_sum (u : sobolevGraphClosure n) :
    (∑ s : Spins n, ‖u.val (s, none)‖ ^ 2) +
      (∑ s : Spins n, ∑ i, ∑ j : Fin 3, ‖u.val (s, some (i, j))‖ ^ 2) = ‖u‖ ^ 2 := by
  change _ = ‖u.val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type]
  exact (Finset.sum_add_distrib).symm

private theorem integral_spinMassAmplitude_sq (u : sobolevGraphClosure n) :
    (∫ x, spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2) =
      ∑ s : Spins n, ‖u.val (s, none)‖ ^ 2 := by
  simp only [spinMassAmplitude, spinMassDensity, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [integral_finset_sum _ (fun s _ => spinorL2_integrable_norm_sq (u.val (s, none)))]
  exact Finset.sum_congr rfl fun s _ => (spinorL2_norm_sq_eq_integral (u.val (s, none))).symm

theorem measurable_closed_spinMassAmplitude (u : sobolevGraphClosure n) :
    Measurable (spinMassAmplitude (fun s x => u.val (s, none) x)) := by
  apply Real.continuous_sqrt.measurable.comp
  exact Finset.measurable_fun_sum _ fun s _ => ((Lp.stronglyMeasurable (u.val (s, none))).measurable.norm.pow_const 2)

theorem integrable_closed_spinMassAmplitude_sq (u : sobolevGraphClosure n) :
    Integrable (fun x => spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2) := by
  simp only [spinMassAmplitude, spinMassDensity, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact integrable_finset_sum _ fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))

/-- The spin amplitude inherits the quantitative L² translation bound from
the actual closed fermionic state. -/
theorem integral_closed_spinMassAmplitude_shift_sq_le (u : sobolevGraphClosure n) (h : Positions n) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    (∫ x, (b (x + h) - b x) ^ 2) ≤ ((n : ℝ) * ‖h‖ ^ 2) * ‖u‖ ^ 2 := by
  intro b
  have hInt (s : Spins n) : Integrable (fun x => ‖u.val (s, none) (x + h) - u.val (s, none) x‖ ^ 2) :=
    (spinorL2_integrable_norm_sq (overlapTranslateComponent h (u.val (s, none)) - u.val (s, none))).congr
      ((overlapTranslateComponent_difference_ae h (u.val (s, none))).mono fun _ he => congrArg (fun z : ℂ => ‖z‖ ^ 2) he)
  have hKin : (∑ s : Spins n, ∑ i, ∑ j : Fin 3, ‖u.val (s, some (i, j))‖ ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [← closed_jet_mass_kinetic_sum u]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∫ x, ∑ s : Spins n, ‖u.val (s, none) (x + h) - u.val (s, none) x‖ ^ 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_finset_sum _ fun s _ => hInt s)
        (Eventually.of_forall fun x => spinMassAmplitude_difference_sq_le (fun s x => u.val (s, none) x) x (x + h))
    _ ≤ _ := by
      rw [integral_finset_sum _ (fun s _ => hInt s)]
      calc
        _ ≤ ∑ s : Spins n, ((n : ℝ) * ‖h‖ ^ 2) * ∑ i, ∑ j : Fin 3, ‖u.val (s, some (i, j))‖ ^ 2 :=
          Finset.sum_le_sum fun s _ => integral_norm_sub_add_sq_le_closed_massEntry u s h
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hKin (by positivity)

set_option maxHeartbeats 1200000 in
/-- The labelled cutoff need not be symmetric. A scalar Lipschitz bound on it
and the physical graph norm control the translation cost of the actual cutoff
amplitude. -/
theorem integral_cutoff_closed_spinMassAmplitude_shift_sq_le (u : sobolevGraphClosure n)
    (θ : Positions n → ℝ) {B : ℝ≥0} (hLip : LipschitzWith B θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1) (h : Positions n) :
    let a := fun x => θ x * spinMassAmplitude (fun s x => u.val (s, none) x) x
    (∫ x, (a (x + h) - a x) ^ 2) ≤
      (Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * ‖u‖) ^ 2 * ‖h‖ ^ 2 := by
  intro a
  let b := spinMassAmplitude (fun s x => u.val (s, none) x)
  let g (x : Positions n) := b (x + h) - b x
  let L := (B : ℝ) * ‖h‖
  have hL : 0 ≤ L := by positivity
  have hbI : Integrable (fun x => b x ^ 2) := integrable_closed_spinMassAmplitude_sq u
  have hb : MemLp b 2 volume := (memLp_two_iff_integrable_sq
    (measurable_closed_spinMassAmplitude u).aestronglyMeasurable).mpr hbI
  have hg : MemLp g 2 volume := (hb.comp_measurePreserving (measurePreserving_add_right volume h)).sub hb
  have hgI : Integrable (fun x => g x ^ 2) := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hMass : (∫ x, b x ^ 2) ≤ ‖u‖ ^ 2 := by
    rw [integral_spinMassAmplitude_sq u, ← closed_jet_mass_kinetic_sum u]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hPoint (x : Positions n) : (a (x + h) - a x) ^ 2 ≤ 2 * g x ^ 2 + (2 * L ^ 2) * b x ^ 2 := by
    have hDiff : |θ (x + h) - θ x| ≤ L := by
      have hB := hLip.dist_le_mul (x + h) x
      simpa only [L, Real.dist_eq, dist_eq_norm, add_sub_cancel_left] using hB
    have hTerm₁ : (θ (x + h) * g x) ^ 2 ≤ g x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by simpa only [one_pow] using
        (pow_le_pow_left₀ (hθ₀ (x + h)) (hθ₁ (x + h)) 2))
    have hTerm₂ : ((θ (x + h) - θ x) * b x) ^ 2 ≤ L ^ 2 * b x ^ 2 := by
      rw [mul_pow, ← sq_abs (θ (x + h) - θ x)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hDiff 2) (sq_nonneg _)
    have hEq : a (x + h) - a x = θ (x + h) * g x + (θ (x + h) - θ x) * b x := by
      dsimp only [a, g, b]
      ring
    rw [hEq]
    nlinarith only [hTerm₁, hTerm₂, sq_nonneg (θ (x + h) * g x - (θ (x + h) - θ x) * b x)]
  calc
    _ ≤ ∫ x, 2 * g x ^ 2 + (2 * L ^ 2) * b x ^ 2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hgI.const_mul _).add (hbI.const_mul _)) (Eventually.of_forall hPoint)
    _ = 2 * (∫ x, g x ^ 2) + (2 * L ^ 2) * (∫ x, b x ^ 2) := by
      rw [integral_add (hgI.const_mul _) (hbI.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (((n : ℝ) * ‖h‖ ^ 2) * ‖u‖ ^ 2) + (2 * L ^ 2) * ‖u‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (integral_closed_spinMassAmplitude_shift_sq_le u h) (by norm_num))
        (mul_le_mul_of_nonneg_left hMass (by positivity))
    _ = _ := by
      dsimp only [L]
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ((n : ℝ) + (B : ℝ) ^ 2))]
      ring

/-- The finite translated overlap of a physical cutoff amplitude is bounded
below by its cutoff mass minus the total quantified translation loss. -/
theorem physicalOverlap_sq_integral_ge_of_closedGraph (u : sobolevGraphClosure n)
    (θ : Positions n → ℝ) {B : ℝ≥0} (hLip : LipschitzWith B θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1) (hNorm : closedMass u ≤ 1)
    (T : Finset (Positions n)) (hT : 0 ∈ T) (p : ℝ)
    (hMass : p ≤ ∫ x, (θ x * spinMassAmplitude (fun s x => u.val (s, none) x) x) ^ 2) :
    let a := fun x => θ x * spinMassAmplitude (fun s x => u.val (s, none) x) x
    let K := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * ‖u‖
    p - 2 * K * (∑ s ∈ T, ‖s‖) ≤ ∫ x, finiteTranslateOverlap T ⟨0, hT⟩ a x ^ 2 := by
  intro a K
  let b := spinMassAmplitude (fun s x => u.val (s, none) x)
  have hbI : Integrable (fun x => b x ^ 2) := integrable_closed_spinMassAmplitude_sq u
  have ha : Measurable a := hLip.continuous.measurable.mul (measurable_closed_spinMassAmplitude u)
  have ha₀ (x : Positions n) : 0 ≤ a x := mul_nonneg (hθ₀ x) (Real.sqrt_nonneg _)
  have hCompare (x : Positions n) : a x ^ 2 ≤ b x ^ 2 := by
    change (θ x * b x) ^ 2 ≤ b x ^ 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by simpa only [one_pow] using
      (pow_le_pow_left₀ (hθ₀ x) (hθ₁ x) 2))
  have haI : Integrable (fun x => a x ^ 2) :=
    hbI.mono' (ha.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hCompare x)
  have hbM : (∫ x, b x ^ 2) = closedMass u := by
    rw [integral_spinMassAmplitude_sq u, closedMass_eq_integral]
    exact Finset.sum_congr rfl fun s _ => spinorL2_norm_sq_eq_integral (u.val (s, none))
  have haNorm : (∫ x, a x ^ 2) ≤ 1 := (integral_mono haI hbI hCompare).trans (hbM.symm ▸ hNorm)
  exact finiteTranslateOverlap_sq_integral_ge_of_L2_translation T hT a ha ha₀
    ((memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr haI) p K (by positivity) hMass haNorm
    (fun s _ => integral_cutoff_closed_spinMassAmplitude_shift_sq_le u θ hLip hθ₀ hθ₁ s)

/-- A total shift budget of `p / (4 * (K + 1))` retains at least half the
original lower bound on the labelled cutoff mass. -/
theorem physicalOverlap_sq_integral_ge_half_of_closedGraph (u : sobolevGraphClosure n)
    (θ : Positions n → ℝ) {B : ℝ≥0} (hLip : LipschitzWith B θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1) (hNorm : closedMass u ≤ 1)
    (T : Finset (Positions n)) (hT : 0 ∈ T) (p : ℝ)
    (hMass : p ≤ ∫ x, (θ x * spinMassAmplitude (fun s x => u.val (s, none) x) x) ^ 2) :
    let a := fun x => θ x * spinMassAmplitude (fun s x => u.val (s, none) x) x
    let K := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * ‖u‖
    4 * (K + 1) * (∑ s ∈ T, ‖s‖) ≤ p →
    p / 2 ≤ ∫ x, finiteTranslateOverlap T ⟨0, hT⟩ a x ^ 2 := by
  intro a K hBudget
  have hBound := physicalOverlap_sq_integral_ge_of_closedGraph u θ hLip hθ₀ hθ₁ hNorm T hT p hMass
  have hTotal : 0 ≤ ∑ s ∈ T, ‖s‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact (show p / 2 ≤ p - 2 * K * (∑ s ∈ T, ‖s‖) by nlinarith only [hBudget, hTotal]).trans hBound

end Isomerization
