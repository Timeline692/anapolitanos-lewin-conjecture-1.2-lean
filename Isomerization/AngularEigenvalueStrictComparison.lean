import Isomerization.AngularShiftedPiconeClip

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section
namespace Isomerization

/-- A reference eigenfunction nonnegative on the positive component
has no larger eigenvalue. If the values coincide, the angular Wronskian
vanishes almost everywhere in each direction of positive weight. -/
theorem haar_nodal_eigenvalueComparison_of_nonnegative_ae_nonzero
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {eigenvalue mu : ℝ}
    {u p : G → ℝ} (hu : AngularFlowEigenfunction flow w eigenvalue u)
    (hp : AngularFlowEigenfunction flow w mu p) (hNodal : ∀ᵐ x ∂ν, p x ≠ 0)
    (a : G) (ha : 0 < u a)
    (hNonneg : ∀ x ∈ pathComponentIn {x | 0 < u x} a, 0 ≤ p x) :
    mu ≤ eigenvalue ∧
      (mu = eigenvalue → ∀ᵐ x ∂ν.restrict (pathComponentIn {x | 0 < u x} a),
        ∀ k, 0 < w k → hu.d₁ k x * p x - u x * hp.d₁ k x = 0) := by
  classical
  let C := pathComponentIn {x | 0 < u x} a
  have hC : IsOpen C := (isOpen_lt continuous_const hu.continuous_f).pathComponentIn a
  have hau : a ∈ C := mem_pathComponentIn_self ha
  have hPos (x : G) (hx : x ∈ C) : 0 < u x :=
    (show x ∈ {y : G | 0 < u y} from pathComponentIn_subset hx)
  obtain ⟨height, hLim, hHeight⟩ := exists_positive_cutoff_ae_avoids_level ν hu.continuous_f.measurable
  let V (j : ℕ) := nodalClip u a (height j)
  let dV (j : ℕ) (k : ι) := nodalClipDerivative u (hu.d₁ k) a (height j)
  have hV (j : ℕ) : Continuous (V j) := continuous_nodalClip hu.continuous_f (hHeight j).1
  have hdV (j : ℕ) (k : ι) : Measurable (dV j k) :=
    measurable_nodalClipDerivative hu.continuous_f (hu.continuous_d₁ k).measurable
  let defect (j : ℕ) (k : ι) (x : G) := w k * (dV j k x - V j x / p x * hp.d₁ k x) ^ 2
  let discrepancy (j : ℕ) := eigenvalue * (∫ x, u x * V j x ∂ν) - mu * (∫ x, V j x ^ 2 ∂ν)
  have hWeak (j : ℕ) :
      mu * (∫ x, V j x ^ 2 ∂ν) ≤ eigenvalue * (∫ x, u x * V j x ∂ν) ∧
        ∀ k, (∫⁻ x, ENNReal.ofReal (defect j k x) ∂ν) ≤ ENNReal.ofReal (discrepancy j) := by
    have hVLip (k : ι) : ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => V j (flow k t * x)) := by
      obtain ⟨K, hK⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        u (hu.d₁ k) (hu.continuous_d₁ k) (hu.first k)
      exact ⟨K, fun x => lipschitzWith_nodalClip a (hHeight j).1.le
        ((hCont k).mul continuous_const) (hK x)⟩
    have hVDeriv (k : ι) : ∀ᵐ x ∂ν, HasDerivAt (fun t => V j (flow k t * x)) (dV j k x) 0 :=
      ((hHeight j).2).mono fun x hx => hasDerivAt_nodalClip hu.continuous_f (hHeight j).1
        ((hCont k).mul continuous_const) (by rw [h₀, one_mul]) hx (hu.first k x)
    obtain ⟨hI, hEq⟩ := haar_angular_eigenfunction_test ν flow w hu hAdd h₀ (V j) (dV j) (hV j)
      (fun k => (hdV j k).aestronglyMeasurable) hVLip hVDeriv
    obtain ⟨hLower, hDefect⟩ := haar_nodal_clip_reference_defect_bound ν flow w hw hCont h₀ hAdd hp
      hNodal u hu.d₁ hu.continuous_f hu.continuous_d₁ hu.first a
      (hHeight j).1 (hHeight j).2 hNonneg hI
    refine ⟨hLower.trans_eq hEq, fun k => ?_⟩
    unfold discrepancy
    rw [← hEq]
    exact hDefect k
  let U := C.indicator u
  have hPoint (x : G) : Tendsto (fun j => V j x) atTop (𝓝 (U x)) := by
    by_cases hx : x ∈ C
    · change Tendsto (fun j => C.indicator (eigenfunctionClip (height j) u) x) atTop
        (𝓝 (C.indicator u x))
      simp only [indicator_of_mem hx, eigenfunctionClip]
      simpa only [sub_zero, max_eq_left (hPos x hx).le] using
        ((tendsto_const_nhds (x := u x)).sub hLim).max (tendsto_const_nhds (x := (0 : ℝ)))
    · change Tendsto (fun j => C.indicator (eigenfunctionClip (height j) u) x) atTop
        (𝓝 (C.indicator u x))
      simpa only [indicator_of_notMem hx] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hNorm (j : ℕ) (x : G) : |V j x| ≤ |u x| := abs_nodalClip_le a (hHeight j).1.le x
  have hI : Integrable (fun x => u x ^ 2) ν :=
    (hu.continuous_f.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSqLim : Tendsto (fun j => ∫ x, V j x ^ 2 ∂ν) atTop (𝓝 (∫ x, U x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
    · exact fun j => ((hV j).pow 2).aestronglyMeasurable
    · exact hI
    · exact fun j => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hNorm j x) 2
    · exact Eventually.of_forall fun x => (hPoint x).pow 2
  have hProdLim : Tendsto (fun j => ∫ x, u x * V j x ∂ν) atTop (𝓝 (∫ x, U x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
    · exact fun j => (hu.continuous_f.mul (hV j)).aestronglyMeasurable
    · exact hI
    · exact fun j => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs (u x), pow_two]
        exact mul_le_mul_of_nonneg_left (hNorm j x) (abs_nonneg _)
    · apply Eventually.of_forall
      intro x
      have hEq : u x * U x = U x ^ 2 := by
        by_cases hx : x ∈ C
        · simp only [U, indicator_of_mem hx, pow_two]
        · simp only [U, indicator_of_notMem hx, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [← hEq]
      exact tendsto_const_nhds.mul (hPoint x)
  have hPositive : 0 < ∫ x, U x ^ 2 ∂ν := by
    have hEq : (fun x => U x ^ 2) = C.indicator (fun x => u x ^ 2) := by
      funext x
      by_cases hx : x ∈ C
      · simp only [U, indicator_of_mem hx]
      · simp only [U, indicator_of_notMem hx, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hUI : Integrable (fun x => U x ^ 2) ν := hEq.symm ▸ hI.indicator hC.measurableSet
    rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hUI, hEq]
    have hS : Function.support (C.indicator (fun x => u x ^ 2)) = C := by
      ext x
      by_cases hx : x ∈ C
      · simp only [Function.mem_support, indicator_of_mem hx, hx, iff_true]
        exact (sq_pos_of_pos (hPos x hx)).ne'
      · simp only [Function.mem_support, indicator_of_notMem hx, ne_self_iff_false, hx]
    rw [hS]
    exact hC.measure_pos ν ⟨a, hau⟩
  have hCompare := le_of_tendsto_of_tendsto (hSqLim.const_mul mu) (hProdLim.const_mul eigenvalue)
    (Eventually.of_forall (fun j => (hWeak j).1))
  refine ⟨(mul_le_mul_iff_left₀ hPositive).mp hCompare, fun hEqual => ?_⟩
  have hDiscrepancy : Tendsto discrepancy atTop (𝓝 0) := by
    simpa only [discrepancy, hEqual, sub_self] using
      (hProdLim.const_mul eigenvalue).sub (hSqLim.const_mul mu)
  rw [ae_all_iff]
  intro k
  by_cases hk : 0 < w k
  · let dU := C.indicator (hu.d₁ k)
    let D (x : G) := ENNReal.ofReal (w k * (dU x - U x / p x * hp.d₁ k x) ^ 2)
    have hDMeas : Measurable D := (measurable_const.mul
      ((((hu.continuous_d₁ k).measurable.indicator hC.measurableSet).sub
        (((hu.continuous_f.measurable.indicator hC.measurableSet).div
          hp.continuous_f.measurable).mul (hp.continuous_d₁ k).measurable)).pow_const 2)).ennreal_ofReal
    have hDPoint (x : G) :
        Tendsto (fun j => ENNReal.ofReal (defect j k x)) atTop (𝓝 (D x)) := by
      have hdPoint : Tendsto (fun j => dV j k x) atTop (𝓝 (dU x)) := by
        by_cases hx : x ∈ C
        · rw [show dU x = hu.d₁ k x from indicator_of_mem hx _]
          apply tendsto_const_nhds.congr'
          exact (hLim.eventually (gt_mem_nhds (hPos x hx))).mono fun j hj => by
            simp only [dV, nodalClipDerivative, show x ∈ pathComponentIn {y | 0 < u y} a from hx,
              indicator_of_mem, eigenfunctionClipGradient, hj, if_true]
        · rw [show dU x = 0 from indicator_of_notMem hx _]
          simpa only [dV, nodalClipDerivative,
            indicator_of_notMem (show x ∉ pathComponentIn {y | 0 < u y} a from hx)] using
            (tendsto_const_nhds (x := (0 : ℝ)))
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.mul
        ((hdPoint.sub (((hPoint x).div_const (p x)).mul tendsto_const_nhds)).pow 2))
    have hDZero : (∫⁻ x, D x ∂ν) = 0 := by
      apply nonpos_iff_eq_zero.mp
      simpa only [ENNReal.ofReal_zero] using lintegral_le_of_pointwise_limit_ofReal ν
        (f := fun j x => ENNReal.ofReal (defect j k x))
        (fun j => (measurable_const.mul (((hdV j k).sub
          (((hV j).measurable.div hp.continuous_f.measurable).mul
            (hp.continuous_d₁ k).measurable)).pow_const 2)).ennreal_ofReal.aemeasurable)
        (ae_of_all _ hDPoint) (fun j => (hWeak j).2 k) hDiscrepancy
    have hDae := (lintegral_eq_zero_iff' hDMeas.aemeasurable).mp hDZero
    have hRest := Filter.Eventually.filter_mono (ae_mono (Measure.restrict_le_self (s := C))) hDae
    have hNodalRest :=
      Filter.Eventually.filter_mono (ae_mono (Measure.restrict_le_self (s := C))) hNodal
    filter_upwards [hRest, hNodalRest, ae_restrict_mem hC.measurableSet] with x hx hpx hxC
    intro _
    change x ∈ C at hxC
    have hLe : w k * (hu.d₁ k x - u x / p x * hp.d₁ k x) ^ 2 ≤ 0 := by
      simpa only [D, dU, U, indicator_of_mem hxC] using ENNReal.ofReal_eq_zero.mp hx
    have hDir : hu.d₁ k x - u x / p x * hp.d₁ k x = 0 := by
      have := nonpos_of_mul_nonpos_right hLe hk
      nlinarith only [this]
    field_simp [hpx] at hDir ⊢
    simpa only [mul_zero] using hDir
  · exact Eventually.of_forall fun _ h => (hk h).elim

/-- A positive component of an angular eigenfunction with smaller
eigenvalue contains a strict negative point of the nonzero reference. -/
theorem exists_negative_reference_in_positive_component_of_angular_eigenvalue_lt
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {eigenvalue mu : ℝ} (hLt : eigenvalue < mu)
    {u p : G → ℝ} (hu : AngularFlowEigenfunction flow w eigenvalue u)
    (hp : AngularFlowEigenfunction flow w mu p) (hNodal : ∀ᵐ x ∂ν, p x ≠ 0)
    (a : G) (ha : 0 < u a) :
    ∃ x ∈ pathComponentIn {x | 0 < u x} a, p x < 0 := by
  by_contra! hNonneg
  exact (not_lt_of_ge (haar_nodal_eigenvalueComparison_of_nonnegative_ae_nonzero ν flow w hw hCont
    h₀ hAdd hu hp hNodal a ha hNonneg).1) hLt

end Isomerization
