import Isomerization.AngularShiftedPiconeClip

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section
namespace Isomerization

private theorem haar_angular_flow_test
    {G ι : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [SecondCountableTopology G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (flow : ι → ℝ → G) (w : ι → ℝ)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t) (h₀ : ∀ k, flow k 0 = 1)
    (du Lu : ι → G → ℝ) (hdu : ∀ k, Continuous (du k)) (hLu : ∀ k, Continuous (Lu k))
    (hSecond : ∀ k x, HasDerivAt (fun t => du k (flow k t * x)) (Lu k x) 0)
    (v : G → ℝ) (dv : ι → G → ℝ) (hv : Continuous v)
    (hMeas : ∀ k, AEStronglyMeasurable (dv k) ν)
    (hLip : ∀ k, ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => v (flow k t * x)))
    (hDeriv : ∀ k, ∀ᵐ x ∂ν, HasDerivAt (fun t => v (flow k t * x)) (dv k x) 0) :
    (∀ k, Integrable (fun x => du k x * dv k x) ν) ∧
      (∫ x, ∑ k, w k * (du k x * dv k x) ∂ν) =
        -(∫ x, (∑ k, w k * Lu k x) * v x ∂ν) := by
  have hProduct (k : ι) : Integrable (fun x => du k x * v x) ν :=
    ((hdu k).mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLap (k : ι) : Integrable (fun x => Lu k x * v x) ν :=
    ((hLu k).mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hParts (k : ι) : Integrable (fun x => du k x * dv k x) ν ∧
      (∫ x, du k x * dv k x ∂ν) = -(∫ x, Lu k x * v x ∂ν) := by
    obtain ⟨Kd, hKd⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
      (du k) (Lu k) (hLu k) (hSecond k)
    obtain ⟨Kv, hKv⟩ := hLip k
    obtain ⟨Bd, hBd⟩ := exists_abs_bound_of_continuous_on_compact (hdu k)
    obtain ⟨Bv, hBv⟩ := exists_abs_bound_of_continuous_on_compact hv
    let K : ℝ≥0 := Bd * Kv + Bv * Kd
    have hProductLip (x : G) : LipschitzWith K (fun t => du k (flow k t * x) * v (flow k t * x)) :=
      lipschitzWith_mul_of_abs_le (hKd x) (hKv x) (fun t => hBd _) (fun t => hBv _)
    exact integral_leftAngularDerivative_mul_test ν (flow k) (h₀ k)
      (du k) (Lu k) v (dv k) (hProduct k) (hLap k)
      ((hdu k).aestronglyMeasurable.mul (hMeas k)) one_pos (fun _ => (K : ℝ))
      (integrable_const _) (ae_of_all _ fun x => by simpa only [Real.nnabs_coe] using (hProductLip x).lipschitzOnWith)
      (ae_of_all _ (hSecond k)) (hDeriv k)
  refine ⟨fun k => (hParts k).1, ?_⟩
  calc
    _ = ∑ k, w k * ∫ x, du k x * dv k x ∂ν := by
      rw [integral_finset_sum _ (fun k _ => ((hParts k).1.const_mul (w k)))]
      simp only [integral_const_mul]
    _ = -(∑ k, w k * ∫ x, Lu k x * v x ∂ν) := by
      simp only [fun k => (hParts k).2, mul_neg, Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finset_sum _ (fun k _ => (hLap k).const_mul (w k))]
      simp only [integral_const_mul]

/-- A positive component of a strict angular supersolution contains a
negative point of the reference eigenfunction. The denominator in the
Picone test is regularized by a positive constant, so the reference need
only be nonzero almost everywhere. The test support comes from the
positive component and its height cutoff. -/
theorem exists_negative_reference_in_positive_component_of_strict_angular_supersolution
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {mu η : ℝ} (hmu : 0 ≤ mu) (hη : 0 < η)
    (u : G → ℝ) (du Lu : ι → G → ℝ) (hu : Continuous u)
    (hdu : ∀ k, Continuous (du k)) (hLu : ∀ k, Continuous (Lu k))
    (hFirst : ∀ k x, HasDerivAt (fun t => u (flow k t * x)) (du k x) 0)
    (hSecond : ∀ k x, HasDerivAt (fun t => du k (flow k t * x)) (Lu k x) 0)
    (hSuper : ∀ x, η ≤ (∑ k, w k * Lu k x) + mu * u x)
    {p : G → ℝ} (hp : AngularFlowEigenfunction flow w mu p) (hNodal : ∀ᵐ x ∂ν, p x ≠ 0)
    (a : G) (ha : 0 < u a) :
    ∃ x ∈ pathComponentIn {x | 0 < u x} a, p x < 0 := by
  classical
  by_contra! hNo
  let C := pathComponentIn {x | 0 < u x} a
  have haC : a ∈ C := mem_pathComponentIn_self ha
  have hNonneg (x : G) (hx : x ∈ C) : 0 ≤ p x := hNo x hx
  obtain ⟨height, hLim, hHeight⟩ := exists_positive_cutoff_ae_avoids_level ν hu.measurable
  have hRadius : 0 < min (u a) (η / (mu + 1)) :=
    lt_min ha (div_pos hη (by linarith))
  obtain ⟨k₀, hk₀⟩ := (hLim.eventually (gt_mem_nhds hRadius)).exists
  let ε := height k₀
  have hε : 0 < ε := (hHeight k₀).1
  have hεa : ε < u a := hk₀.trans_le (min_le_left _ _)
  have hGap : mu * ε < η := by
    have hh := (lt_div_iff₀ (by linarith : 0 < mu + 1)).mp (hk₀.trans_le (min_le_right _ _))
    nlinarith only [hh, hε]
  let V := nodalClip u a ε
  let dV (k : ι) := nodalClipDerivative u (du k) a ε
  let A (x : G) := ∑ k, w k * (du k x * dV k x)
  have hV : Continuous V := continuous_nodalClip hu hε
  have hVI : Integrable V ν := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVSqI : Integrable (fun x => V x ^ 2) ν :=
    (hV.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV₀ (x : G) : 0 ≤ V x := by
    exact indicator_nonneg (fun _ _ => le_max_right _ _) x
  have hVoff (x : G) (hx : x ∉ C) : V x = 0 := indicator_of_notMem hx _
  have hVpos : 0 < V a := by
    change 0 < C.indicator (eigenfunctionClip ε u) a
    rw [indicator_of_mem haC, eigenfunctionClip, max_eq_left (sub_nonneg.mpr hεa.le)]
    exact sub_pos.mpr hεa
  have hPositive : 0 < ∫ x, V x ∂ν := by
    rw [integral_pos_iff_support_of_nonneg hV₀ hVI]
    have hEq : Function.support V = {x | 0 < V x} := by
      ext x
      change V x ≠ 0 ↔ 0 < V x
      exact ⟨fun h => lt_of_le_of_ne (hV₀ x) h.symm, ne_of_gt⟩
    rw [hEq]
    exact (isOpen_lt continuous_const hV).measure_pos ν ⟨a, hVpos⟩
  have hVLip (k : ι) : ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => V (flow k t * x)) := by
    obtain ⟨K, hK⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
      u (du k) (hdu k) (hFirst k)
    exact ⟨K, fun x => lipschitzWith_nodalClip a hε.le ((hCont k).mul continuous_const) (hK x)⟩
  have hVDeriv (k : ι) : ∀ᵐ x ∂ν, HasDerivAt (fun t => V (flow k t * x)) (dV k x) 0 :=
    ((hHeight k₀).2).mono fun x hx => hasDerivAt_nodalClip hu hε
      ((hCont k).mul continuous_const) (by rw [h₀, one_mul]) hx (hFirst k x)
  obtain ⟨hAI', hIBP⟩ := haar_angular_flow_test ν flow w hAdd h₀ du Lu hdu hLu hSecond V dV hV
    (fun k => (measurable_nodalClipDerivative hu (hdu k).measurable).aestronglyMeasurable) hVLip hVDeriv
  have hUpper : (∫ x, A x ∂ν) ≤ mu * (∫ x, V x ^ 2 ∂ν) + (mu * ε - η) * ∫ x, V x ∂ν := by
    conv_lhs => rw [hIBP, ← integral_neg]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hVSqI.const_mul mu)
      (hVI.const_mul (mu * ε - η))]
    have hContL : Continuous (fun x => -((∑ k, w k * Lu k x) * V x)) :=
      ((continuous_finset_sum _ fun k _ => continuous_const.mul (hLu k)).mul hV).neg
    apply integral_mono (hContL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hVSqI.const_mul mu).add (hVI.const_mul (mu * ε - η)))
    intro x
    have hBound : -((∑ k, w k * Lu k x) * V x) ≤ (mu * u x - η) * V x := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hSuper x]) (hV₀ x)
    refine hBound.trans_eq ?_
    change (mu * u x - η) * V x = mu * V x ^ 2 + (mu * ε - η) * V x
    by_cases hx : x ∈ C ∧ ε < u x
    · have hClip : V x = u x - ε := by
        change C.indicator (eigenfunctionClip ε u) x = _
        rw [indicator_of_mem hx.1, eigenfunctionClip, max_eq_left (sub_nonneg.mpr hx.2.le)]
      rw [hClip]
      ring
    · have hClip : V x = 0 := by
        by_cases hxC : x ∈ C
        · change C.indicator (eigenfunctionClip ε u) x = 0
          rw [indicator_of_mem hxC, eigenfunctionClip, max_eq_right]
          exact sub_nonpos.mpr (le_of_not_gt fun h => hx ⟨hxC, h⟩)
        · exact hVoff x hxC
      simp only [hClip, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  have hLow : mu * (∫ x, V x ^ 2 ∂ν) ≤ ∫ x, A x ∂ν :=
    haar_nodal_clip_reference_bound ν flow w hw hCont h₀ hAdd hp hNodal
      u du hu hdu hFirst a hε (hHeight k₀).2 hNonneg hAI'
  have hNeg : (mu * ε - η) * (∫ x, V x ∂ν) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hGap) hPositive
  linarith only [hLow, hUpper, hNeg]

end Isomerization
