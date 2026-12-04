import Isomerization.FragmentTranslationRegularizedCenteredForce
import Isomerization.FragmentTranslationForceAxisLimit

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive radial finite-difference integral for the physical force
produces a mass-orthogonal closed perturbation with a quantitative actual
mixed derivative in one Cartesian basis direction. -/
theorem exists_cartesian_centered_polarized_force_ge_of_radial_overlap
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : ι → Spatial)
    (a : ι) (e : Spatial) (he : ‖e‖ = 1) (Ω : Set (Positions m.electrons))
    (u : sobolevGraphClosure m.electrons) (T : Finset (Positions m.electrons)) (hT : T.Nonempty)
    (σ θ : Positions m.electrons → ℝ)
    (hΩ : IsClosed Ω) (hu : closedMass u = 1)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (hθSupp : ∀ (q : Equiv.Perm (Fin m.electrons)) x, θ (x ∘ q) ≠ 0 → x ∈ Ω)
    (hCancel : ∑ s ∈ T, σ s = 0) (β : ℝ) (hβ : 0 < β) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d →
    ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      (closedMassPair m.electrons u w).re = 0 ∧
      β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro b d hRadial
  have hb₀ (x : Positions m.electrons) : 0 ≤ b x := Real.sqrt_nonneg _
  have hd : Measurable d := measurable_finiteTranslateOverlap T hT _
    (hθ.continuous.measurable.mul (measurable_closed_spinMassAmplitude u))
  have hd₀ (x : Positions m.electrons) : 0 ≤ d x :=
    Finset.le_inf' _ _ fun s _ => mul_nonneg (hθ₀ (x + s)) (hb₀ (x + s))
  have hdB (s : Positions m.electrons) (hs : s ∈ T) (x : Positions m.electrons) : d (x - s) ≤ b x := by
    have hLe := Finset.inf'_le (f := fun q => θ (x - s + q) * b (x - s + q)) hs
    exact (by simpa only [sub_add_cancel] using hLe : d (x - s) ≤ θ x * b x).trans
      (mul_le_of_le_one_left (hb₀ x) (hθ₁ x))
  obtain ⟨k, hk⟩ := exists_cartesian_axis_forceOverlapLimit_ge_abs m Y r hr c a e he T σ d
    u hd hd₀ hdB β hβ hRadial
  let h := fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))
  obtain ⟨_, hGraph, hL⟩ := exists_closedFragmentTranslation_regularized_centered_force m Y r hr c h Ω u
    T hT σ θ hΩ hu hSep hRigid hθ hθc hθ₀ hθ₁ hθSupp hCancel
  let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  let J := fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
  let g := fun ε => labelledRegularizedOverlapMultiplier T σ b d ε
  let μ := fun ε => ∫ x, g ε x * b x ^ 2
  let L := fun ε => (∫ x, g ε x * K x * b x ^ 2) - deriv J 0 * μ ε
  let M := fragmentTranslationPhysicalForceOverlapLimit m Y r c h T σ d
  have hL' : Tendsto L (𝓝[Ioi (0 : ℝ)] 0) (𝓝 M) := hL
  have hAbs : Tendsto (fun ε => |L ε|) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 |M|) :=
    continuous_abs.continuousAt.tendsto.comp hL'
  have hM : β / 3 ≤ |M| := hk
  have hlt : β / 6 < |M| := by linarith only [hβ, hM]
  have hNear : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, β / 6 < |L ε| := hAbs.eventually (lt_mem_nhds hlt)
  have hPositive : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, 0 < ε :=
    self_mem_nhdsWithin
  obtain ⟨ε, hε, hSlope⟩ := (hPositive.and hNear).exists
  obtain ⟨v, _, _, _, hOrth, hDeriv⟩ := hGraph ε hε
  let w := v - (μ ε : ℂ) • u
  have hSlopeEq : deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w) 0 =
      L ε := hDeriv.deriv
  refine ⟨k, w, hOrth, ?_⟩
  change β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w) 0|
  rw [hSlopeEq]
  exact hSlope.le

omit [Fintype ι] [DecidableEq ι] in
/-- Centring the labelled regularized test preserves uniform graph control:
the subtracted scalar is bounded by the sum of the absolute sign weights. -/
theorem norm_centered_labelledRegularizedOverlapTrial_le {n : ℕ}
    (u v : sobolevGraphClosure n) (hu : closedMass u = 1)
    (T : Finset (Positions n)) (σ d : Positions n → ℝ) (hd : Measurable d)
    (hD₀ : ∀ s ∈ T, ∀ x, 0 ≤ d (x - s))
    (hD : ∀ s ∈ T, ∀ x, d (x - s) ≤ spinMassAmplitude (fun s z => u.val (s, none) z) x)
    {ε : ℝ} (hε : 0 < ε) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let g := labelledRegularizedOverlapMultiplier T σ b d ε
    let μ := ∫ x, g x * b x ^ 2
    ‖v - (μ : ℂ) • u‖ ≤ ‖v‖ + (∑ s ∈ T, |σ s|) * ‖u‖ := by
  intro b g μ
  let C := ∑ s ∈ T, |σ s|
  have hb : Measurable b := measurable_closed_spinMassAmplitude u
  have hMeas : Measurable g := by
    unfold g labelledRegularizedOverlapMultiplier
    exact Finset.measurable_fun_sum _ fun s _ => measurable_const.mul
      (((hd.comp (measurable_id.sub measurable_const)).pow_const 2).div
        ((hb.pow_const 2).add measurable_const))
  have hBint : Integrable (fun x => b x ^ 2) := integrable_closed_spinMassAmplitude_sq u
  have hOne : (∫ x, b x ^ 2) = 1 := by
    simp only [b, spinMassAmplitude, spinMassDensity,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [integral_finset_sum _ (fun s _ => spinorL2_integrable_norm_sq (u.val (s, none)))]
    exact (closedMass_eq_integral u).symm.trans hu
  have hPoint (x : Positions n) : |g x * b x ^ 2| ≤ C * b x ^ 2 := by
    have hg := norm_labelledRegularizedOverlapMultiplier_le T σ
      (fun s hs => hD₀ s hs x) (fun s hs => hD s hs x) hε
    rw [abs_mul, abs_of_nonneg (sq_nonneg (b x))]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hg) (sq_nonneg _)
  have hGi : Integrable (fun x => g x * b x ^ 2) :=
    (hBint.const_mul C).mono' (hMeas.mul (hb.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hPoint x)
  have hμ : |μ| ≤ C := calc
    _ ≤ ∫ x, |g x * b x ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * b x ^ 2 := integral_mono hGi.abs (hBint.const_mul C) hPoint
    _ = C := by rw [integral_const_mul, hOne, mul_one]
  exact (norm_sub_le _ _).trans (add_le_add_left (by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hμ (norm_nonneg _)) _)

end Isomerization
