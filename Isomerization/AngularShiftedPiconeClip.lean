import Isomerization.AngularNodalHaar

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Isomerization

theorem lintegral_le_of_pointwise_limit_ofReal
    {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {f : ℕ → X → ℝ≥0∞} {g : X → ℝ≥0∞} {b : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, AEMeasurable (f n) ν)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hBound : ∀ n, (∫⁻ x, f n x ∂ν) ≤ ENNReal.ofReal (b n))
    (hLimit : Tendsto b atTop (𝓝 B)) :
    (∫⁻ x, g x ∂ν) ≤ ENNReal.ofReal B := by
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂ν :=
      lintegral_congr_ae (hPoint.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂ν) atTop := lintegral_liminf_le' hf
    _ ≤ liminf (fun n => ENNReal.ofReal (b n)) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hBound)
    _ = _ := (ENNReal.tendsto_ofReal hLimit).liminf_eq

/-- The shifted Picone tests bound each directional defect on a clipped
positive component, even when the nonnegative reference has interior zeros.
The unshifted integrand is interpreted almost everywhere. -/
theorem haar_nodal_clip_reference_defect_bound
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {mu : ℝ} {p : G → ℝ} (hp : AngularFlowEigenfunction flow w mu p) (hNodal : ∀ᵐ x ∂ν, p x ≠ 0)
    (u : G → ℝ) (du : ι → G → ℝ) (hu : Continuous u)
    (hdu : ∀ k, Continuous (du k))
    (hFirst : ∀ k x, HasDerivAt (fun t => u (flow k t * x)) (du k x) 0)
    (a : G) {ε : ℝ} (hε : 0 < ε) (hLevel : ∀ᵐ x ∂ν, u x ≠ ε)
    (hNonneg : ∀ x ∈ pathComponentIn {x | 0 < u x} a, 0 ≤ p x) :
    let V := nodalClip u a ε
    let dV (k : ι) := nodalClipDerivative u (du k) a ε
    (∀ k, Integrable (fun x => du k x * dV k x) ν) →
    let energy := ∫ x, ∑ k, w k * (du k x * dV k x) ∂ν
    mu * (∫ x, V x ^ 2 ∂ν) ≤ energy ∧
      ∀ k, (∫⁻ x, ENNReal.ofReal (w k * (dV k x - V x / p x * hp.d₁ k x) ^ 2) ∂ν) ≤
        ENNReal.ofReal (energy - mu * (∫ x, V x ^ 2 ∂ν)) := by
  intro V dV hVI energy
  classical
  let C := pathComponentIn {x | 0 < u x} a
  let A (x : G) := ∑ k, w k * (du k x * dV k x)
  have hAI : Integrable A ν := integrable_finset_sum _ fun k _ => (hVI k).const_mul (w k)
  have hVoff (x : G) (hx : x ∉ C) : V x = 0 := indicator_of_notMem hx _
  have hV : Continuous V := continuous_nodalClip hu hε
  have hVSqI : Integrable (fun x => V x ^ 2) ν :=
    (hV.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let W (δ : ℝ) := nodalPiconeTest u (fun x => p x + δ) a ε
  let dW (δ : ℝ) (k : ι) := nodalPiconeDerivative u (fun x => p x + δ) (du k) (hp.d₁ k) a ε
  have hW (δ : ℝ) (hδ : 0 < δ) : Continuous (W δ) :=
    continuous_nodalPiconeTest hu (hp.continuous_f.add continuous_const) hε
      (fun x hx => add_pos_of_nonneg_of_pos (hNonneg x hx) hδ)
  let defect (δ : ℝ) (k : ι) (x : G) := w k * (dV k x - V x / (p x + δ) * hp.d₁ k x) ^ 2
  have hLower (δ : ℝ) (hδ : 0 < δ) :
      mu * (∫ x, p x * W δ x ∂ν) ≤ energy ∧
        ∀ k, (∫⁻ x, ENNReal.ofReal (defect δ k x) ∂ν) ≤
          ENNReal.ofReal (energy - mu * (∫ x, p x * W δ x ∂ν)) := by
    let pδ (x : G) := p x + δ
    have hpδ (x : G) (hx : x ∈ C) : 0 < pδ x := add_pos_of_nonneg_of_pos (hNonneg x hx) hδ
    have hpδDeriv (k : ι) (x : G) :
        HasDerivAt (fun t => pδ (flow k t * x)) (hp.d₁ k x) 0 := (hp.first k x).add_const δ
    have hWLip (k : ι) : ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => W δ (flow k t * x)) := by
      obtain ⟨Ku, hKu⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        u (du k) (hdu k) (hFirst k)
      obtain ⟨Kp, hKp⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        pδ (hp.d₁ k) (hp.continuous_d₁ k) (hpδDeriv k)
      obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous_on_compact hu
      let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
      refine ⟨_, fun x => lipschitzWith_nodalPiconeTest a hε.le ((hCont k).mul continuous_const)
        (show 0 < δ' from hδ) (hKu x) (hKp x) (fun t => hB _) ?_⟩
      exact fun y hy => le_add_of_nonneg_left (hNonneg y hy.1)
    have hWDeriv (k : ι) : ∀ᵐ x ∂ν, HasDerivAt (fun t => W δ (flow k t * x)) (dW δ k x) 0 :=
      hLevel.mono fun x hx => hasDerivAt_nodalPiconeTest hu hε hpδ
        ((hCont k).mul continuous_const) (by rw [h₀, one_mul]) hx (hFirst k x) (hpδDeriv k x)
    obtain ⟨hWI, hWEq⟩ := haar_angular_eigenfunction_test ν flow w hp hAdd h₀ (W δ) (dW δ)
      (hW δ hδ) (fun k => (measurable_nodalPiconeDerivative hu
        (hp.continuous_f.add continuous_const).measurable
        (hdu k).measurable (hp.continuous_d₁ k).measurable).aestronglyMeasurable) hWLip hWDeriv
    let tested (x : G) := ∑ k, w k * (hp.d₁ k x * dW δ k x)
    have hTestI : Integrable tested ν :=
      integrable_finset_sum _ fun k _ => (hWI k).const_mul (w k)
    have hIdentity (k : ι) (x : G) :
        w k * (du k x * dV k x) - w k * (hp.d₁ k x * dW δ k x) = defect δ k x := by
      by_cases hx : x ∈ C
      · have hGrad : dW δ k x =
          2 * V x / pδ x * dV k x - V x ^ 2 / pδ x ^ 2 * hp.d₁ k x := by
          change x ∈ pathComponentIn {x | 0 < u x} a at hx
          simp only [dW, V, dV, pδ, nodalPiconeDerivative, nodalClipDerivative, nodalClip,
            indicator_of_mem hx, piconeTestGradient, smul_eq_mul]
        have hSelf : du k x * dV k x = dV k x ^ 2 := by
          change x ∈ pathComponentIn {x | 0 < u x} a at hx
          by_cases he : ε < u x <;>
            simp only [dV, nodalClipDerivative, indicator_of_mem hx, eigenfunctionClipGradient,
              he, if_true, if_false, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), pow_two]
        change _ = w k * (dV k x - V x / pδ x * hp.d₁ k x) ^ 2
        rw [hGrad, hSelf]
        field_simp [(hpδ x hx).ne']
        ring
      · change x ∉ pathComponentIn {x | 0 < u x} a at hx
        simp [defect, dW, dV, nodalPiconeDerivative, nodalClipDerivative,
          hVoff x hx, indicator_of_notMem hx]
    have hSum (x : G) : ∑ k, defect δ k x = A x - tested x := by
      simp only [A, tested, ← Finset.sum_sub_distrib, hIdentity]
    have hNonnegDef (k x) : 0 ≤ defect δ k x := mul_nonneg (hw k) (sq_nonneg _)
    have hDiffNonneg (x) : 0 ≤ A x - tested x := by
      rw [← hSum]
      exact Finset.sum_nonneg fun k _ => hNonnegDef k x
    have hDiffIntegral : (∫ x, A x - tested x ∂ν) =
        energy - mu * (∫ x, p x * W δ x ∂ν) := by
      rw [integral_sub hAI hTestI]
      exact congrArg ((∫ x, A x ∂ν) - ·) hWEq
    refine ⟨sub_nonneg.mp (hDiffIntegral ▸ integral_nonneg hDiffNonneg), fun k => ?_⟩
    have hDiffI : Integrable (fun x => A x - tested x) ν := hAI.sub hTestI
    rw [← hDiffIntegral, ofReal_integral_eq_lintegral_ofReal hDiffI (ae_of_all _ hDiffNonneg)]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by
      rw [← hSum]
      exact Finset.single_le_sum (fun j _ => hNonnegDef j x) (Finset.mem_univ k))
  let δ (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  have hδLim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hConv : Tendsto (fun j => ∫ x, p x * W (δ j) x ∂ν) atTop (𝓝 (∫ x, V x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => V x ^ 2)
    · exact fun j => (hp.continuous_f.mul (hW (δ j) (hδ j))).aestronglyMeasurable
    · exact hVSqI
    · intro j
      apply Eventually.of_forall
      intro x
      change ‖p x * (V x ^ 2 / (p x + δ j))‖ ≤ V x ^ 2
      by_cases hx : x ∈ C
      · have hpx := hNonneg x hx
        have hpD : 0 < p x + δ j := add_pos_of_nonneg_of_pos hpx (hδ j)
        rw [Real.norm_of_nonneg (mul_nonneg hpx (div_nonneg (sq_nonneg _) hpD.le)),
          ← mul_div_assoc]
        apply (div_le_iff₀ hpD).mpr
        rw [mul_comm (V x ^ 2) (p x + δ j)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hδ j).le) (sq_nonneg _)
      · simp only [hVoff x hx, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero, norm_zero, le_refl]
    · filter_upwards [hNodal] with x hx
      have hD : Tendsto (fun j => p x + δ j) atTop (𝓝 (p x)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := p x)).add hδLim
      have h := (tendsto_const_nhds (x := p x)).mul
        ((tendsto_const_nhds (x := V x ^ 2)).div hD hx)
      change Tendsto (fun j => p x * (V x ^ 2 / (p x + δ j))) atTop (𝓝 (V x ^ 2))
      convert h using 2
      field_simp [hx]
  refine ⟨le_of_tendsto' (hConv.const_mul mu) (fun j => (hLower (δ j) (hδ j)).1), fun k => ?_⟩
  have hDV : Measurable (dV k) :=
    measurable_nodalClipDerivative hu (hdu k).measurable
  apply lintegral_le_of_pointwise_limit_ofReal ν (f := fun j x => ENNReal.ofReal (defect (δ j) k x))
    (b := fun j => energy - mu * ∫ x, p x * W (δ j) x ∂ν)
  · intro j
    exact (measurable_const.mul ((hDV.sub
      ((hV.measurable.div (hp.continuous_f.measurable.add measurable_const)).mul
        (hp.continuous_d₁ k).measurable)).pow_const 2)).aemeasurable.ennreal_ofReal
  · filter_upwards [hNodal] with x hx
    have hD : Tendsto (fun j => p x + δ j) atTop (𝓝 (p x)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := p x)).add hδLim
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.mul ((tendsto_const_nhds.sub
      (((tendsto_const_nhds (x := V x)).div hD hx).mul tendsto_const_nhds)).pow 2))
  · exact fun j => (hLower (δ j) (hδ j)).2 k
  · exact tendsto_const_nhds.sub (hConv.const_mul mu)

/-- The shifted comparison gives the reference eigenfunction's spectral
lower bound on a clipped positive component. -/
theorem haar_nodal_clip_reference_bound
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {mu : ℝ} {p : G → ℝ} (hp : AngularFlowEigenfunction flow w mu p) (hNodal : ∀ᵐ x ∂ν, p x ≠ 0)
    (u : G → ℝ) (du : ι → G → ℝ) (hu : Continuous u)
    (hdu : ∀ k, Continuous (du k))
    (hFirst : ∀ k x, HasDerivAt (fun t => u (flow k t * x)) (du k x) 0)
    (a : G) {ε : ℝ} (hε : 0 < ε) (hLevel : ∀ᵐ x ∂ν, u x ≠ ε)
    (hNonneg : ∀ x ∈ pathComponentIn {x | 0 < u x} a, 0 ≤ p x) :
    let V := nodalClip u a ε
    let dV (k : ι) := nodalClipDerivative u (du k) a ε
    (∀ k, Integrable (fun x => du k x * dV k x) ν) →
    mu * (∫ x, V x ^ 2 ∂ν) ≤ ∫ x, ∑ k, w k * (du k x * dV k x) ∂ν := by
  intro V dV hVI
  exact (haar_nodal_clip_reference_defect_bound ν flow w hw hCont h₀ hAdd hp hNodal u du hu hdu
    hFirst a hε hLevel hNonneg hVI).1

end Isomerization
