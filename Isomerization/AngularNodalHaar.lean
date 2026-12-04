import Isomerization.AngularFlowHaar
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Filter Set
open scoped NNReal BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

private theorem testIntegral_restrict_of_supported
    {X : Type*} [MeasurableSpace X] (ν : Measure X) {C : Set X} (hC : MeasurableSet C)
    {f g : X → ℝ} (hg : Integrable g ν)
    (hEq : EqOn f g C) (hZero : ∀ x ∉ C, g x = 0) :
    Integrable f (ν.restrict C) ∧ (∫ x, f x ∂ν.restrict C) = ∫ x, g x ∂ν := by
  refine ⟨(hg.mono_measure Measure.restrict_le_self).congr
    ((ae_restrict_mem hC).mono fun x hx => (hEq hx).symm), ?_⟩
  rw [← integral_indicator hC]
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ C
    · simpa only [indicator_of_mem hx] using hEq hx
    · rw [indicator_of_notMem hx, hZero x hx])

/-- Apply the two clipped Haar tests to one nodal component and pass to
zero cutoff height. Equality of the two eigenvalues forces every positive
weight directional derivative of the quotient to vanish almost everywhere. -/
theorem haar_nodal_eigenvalueComparison
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [LocPathConnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]
    (flow : ι → ℝ → G) (w : ι → ℝ) (hw : ∀ k, 0 < w k)
    (hCont : ∀ k, Continuous (flow k)) (h₀ : ∀ k, flow k 0 = 1)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t)
    {eigenvalue μ : ℝ} {u p : G → ℝ} (hu : AngularFlowEigenfunction flow w eigenvalue u)
    (hp : AngularFlowEigenfunction flow w μ p) (a : G) (ha : 0 < u a)
    (hPos : ∀ x ∈ pathComponentIn {x | 0 < u x} a, 0 < p x) :
    μ ≤ eigenvalue ∧ (μ = eigenvalue → ∀ᵐ x ∂ν.restrict (pathComponentIn {x | 0 < u x} a),
      ∀ k, (1 / p x) * hu.d₁ k x - (u x / p x ^ 2) * hp.d₁ k x = 0) := by
  classical
  let C := pathComponentIn {x | 0 < u x} a
  have hC : IsOpen C := (isOpen_lt continuous_const hu.continuous_f).pathComponentIn a
  have haC : a ∈ C := mem_pathComponentIn_self ha
  have huPos (x) (hx : x ∈ C) : 0 < u x :=
    (show x ∈ {y | 0 < u y} from pathComponentIn_subset hx)
  let U := C.piecewise u (fun _ => 1)
  let P := C.piecewise p (fun _ => 1)
  have hU_eq (x) (hx : x ∈ C) : U x = u x := piecewise_eq_of_mem _ _ _ hx
  have hP_eq (x) (hx : x ∈ C) : P x = p x := piecewise_eq_of_mem _ _ _ hx
  have hU (x) : 0 < U x := by
    by_cases hx : x ∈ C
    · simpa only [hU_eq x hx] using huPos x hx
    · simpa only [U, piecewise_eq_of_notMem _ _ _ hx] using (zero_lt_one : (0 : ℝ) < 1)
  have hP (x) : 0 < P x := by
    by_cases hx : x ∈ C
    · simpa only [hP_eq x hx] using hPos x hx
    · simpa only [P, piecewise_eq_of_notMem _ _ _ hx] using (zero_lt_one : (0 : ℝ) < 1)
  have hU_meas : Measurable U := hu.continuous_f.measurable.piecewise hC.measurableSet measurable_const
  have hMass : Integrable (fun x => U x ^ 2) (ν.restrict C) := by
    have huSq : Integrable (fun x => u x ^ 2) ν :=
      (hu.continuous_f.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (huSq.mono_measure Measure.restrict_le_self).congr
      ((ae_restrict_mem hC.measurableSet).mono fun x hx => by
        change u x ^ 2 = U x ^ 2
        rw [hU_eq x hx])
  have hMassPos : 0 < ∫ x, U x ^ 2 ∂ν.restrict C := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hMass]
    have hSupport : Function.support (fun x => U x ^ 2) = univ := by
      ext x
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (sq_pos_of_pos (hU x)).ne'
    rw [hSupport, Measure.restrict_apply_univ]
    exact hC.measure_pos ν ⟨a, haC⟩
  obtain ⟨ε, hLim, hε⟩ := exists_positive_cutoff_ae_avoids_level ν hu.continuous_f.measurable
  let du := weightedAngularGradient w hu.d₁
  let dp := weightedAngularGradient w hp.d₁
  have hTests (n : ℕ) :
      (Integrable (fun x => ⟪du x, eigenfunctionClipGradient (ε n) U du x⟫_ℝ) (ν.restrict C) ∧
        (∫ x, ⟪du x, eigenfunctionClipGradient (ε n) U du x⟫_ℝ ∂ν.restrict C) =
          eigenvalue * ∫ x, U x * eigenfunctionClip (ε n) U x ∂ν.restrict C) ∧
      (Integrable (fun x => ⟪dp x, piconeTestGradient (ε n) U P du dp x⟫_ℝ) (ν.restrict C) ∧
        (∫ x, ⟪dp x, piconeTestGradient (ε n) U P du dp x⟫_ℝ ∂ν.restrict C) =
          μ * ∫ x, eigenfunctionClip (ε n) U x ^ 2 ∂ν.restrict C) := by
    let δ := ε n
    have hδ : 0 < δ := (hε n).1
    let V := nodalClip u a δ
    let W := nodalPiconeTest u p a δ
    let dV (k : ι) := nodalClipDerivative u (hu.d₁ k) a δ
    let dW (k : ι) := nodalPiconeDerivative u p (hu.d₁ k) (hp.d₁ k) a δ
    have hV : Continuous V := continuous_nodalClip hu.continuous_f hδ
    have hW : Continuous W := continuous_nodalPiconeTest hu.continuous_f hp.continuous_f hδ hPos
    have hVmeas (k : ι) : AEStronglyMeasurable (dV k) ν :=
      (measurable_nodalClipDerivative hu.continuous_f
        (hu.continuous_d₁ k).measurable).aestronglyMeasurable
    have hWmeas (k : ι) : AEStronglyMeasurable (dW k) ν :=
      (measurable_nodalPiconeDerivative hu.continuous_f hp.continuous_f.measurable
        (hu.continuous_d₁ k).measurable (hp.continuous_d₁ k).measurable).aestronglyMeasurable
    have hVLip (k : ι) : ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => V (flow k t * x)) := by
      obtain ⟨K, hK⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        u (hu.d₁ k) (hu.continuous_d₁ k) (hu.first k)
      exact ⟨K, fun x => lipschitzWith_nodalClip a hδ.le ((hCont k).mul continuous_const) (hK x)⟩
    have hWLip (k : ι) : ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => W (flow k t * x)) := by
      obtain ⟨Ku, hKu⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        u (hu.d₁ k) (hu.continuous_d₁ k) (hu.first k)
      obtain ⟨Kp, hKp⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
        p (hp.d₁ k) (hp.continuous_d₁ k) (hp.first k)
      obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous_on_compact hu.continuous_f
      obtain ⟨b, hb, hGuard⟩ := exists_pos_reference_bound_on_nodalComponent_cutoff
        hu.continuous_f hp.continuous_f a hPos hδ
      let b' : ℝ≥0 := ⟨b, hb.le⟩
      exact ⟨_, fun x => lipschitzWith_nodalPiconeTest a hδ.le ((hCont k).mul continuous_const)
        (show 0 < b' from hb) (hKu x) (hKp x) (fun t => hB _) hGuard⟩
    have hVDeriv (k : ι) : ∀ᵐ x ∂ν, HasDerivAt (fun t => V (flow k t * x)) (dV k x) 0 :=
      ((hε n).2).mono fun x hx => hasDerivAt_nodalClip hu.continuous_f hδ
        ((hCont k).mul continuous_const) (by rw [h₀, one_mul]) hx (hu.first k x)
    have hWDeriv (k : ι) : ∀ᵐ x ∂ν, HasDerivAt (fun t => W (flow k t * x)) (dW k x) 0 :=
      ((hε n).2).mono fun x hx => hasDerivAt_nodalPiconeTest hu.continuous_f hδ hPos
        ((hCont k).mul continuous_const) (by rw [h₀, one_mul]) hx (hu.first k x) (hp.first k x)
    obtain ⟨hVI, hVEq⟩ := haar_angular_eigenfunction_test ν flow w hu hAdd h₀ V dV hV hVmeas hVLip hVDeriv
    obtain ⟨hWI, hWEq⟩ := haar_angular_eigenfunction_test ν flow w hp hAdd h₀ W dW hW hWmeas hWLip hWDeriv
    have hdV_eq (x) (hx : x ∈ C) :
        weightedAngularGradient w dV x = eigenfunctionClipGradient δ U du x := by
      have hx' : x ∈ pathComponentIn {y | 0 < u y} a := hx
      by_cases h : δ < u x
      · simp only [eigenfunctionClipGradient, hU_eq x hx, h, if_true]
        ext k
        simp only [weightedAngularGradient_apply, dV, nodalClipDerivative, indicator_of_mem hx',
          eigenfunctionClipGradient, h, if_true, du]
      · simp only [eigenfunctionClipGradient, hU_eq x hx, h, if_false]
        ext k
        simp [weightedAngularGradient_apply, dV, nodalClipDerivative, indicator_of_mem hx',
          eigenfunctionClipGradient, h]
    have hdW_eq (x) (hx : x ∈ C) :
        weightedAngularGradient w dW x = piconeTestGradient δ U P du dp x := by
      have hx' : x ∈ pathComponentIn {y | 0 < u y} a := hx
      ext k
      simp only [piconeTestGradient, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ← hdV_eq x hx, weightedAngularGradient_apply, dW, nodalPiconeDerivative, indicator_of_mem hx',
        hU_eq x hx, hP_eq x hx, eigenfunctionClip, du, dp, dV, nodalClipDerivative]
      ring
    have hVR := testIntegral_restrict_of_supported ν hC.measurableSet
      (integrable_finset_sum Finset.univ fun k _ => (hVI k).const_mul (w k))
      (f := fun x => ⟪du x, eigenfunctionClipGradient δ U du x⟫_ℝ)
      (fun x hx => by
        change ⟪du x, eigenfunctionClipGradient δ U du x⟫_ℝ = _
        rw [← hdV_eq x hx]
        exact inner_weightedAngularGradient w (fun k => (hw k).le) hu.d₁ dV x)
      (fun x hx => by
        have hx' : x ∉ pathComponentIn {y | 0 < u y} a := hx
        simp [dV, nodalClipDerivative, indicator_of_notMem hx'])
    have hWR := testIntegral_restrict_of_supported ν hC.measurableSet
      (integrable_finset_sum Finset.univ fun k _ => (hWI k).const_mul (w k))
      (f := fun x => ⟪dp x, piconeTestGradient δ U P du dp x⟫_ℝ)
      (fun x hx => by
        change ⟪dp x, piconeTestGradient δ U P du dp x⟫_ℝ = _
        rw [← hdW_eq x hx]
        exact inner_weightedAngularGradient w (fun k => (hw k).le) hp.d₁ dW x)
      (fun x hx => by
        have hx' : x ∉ pathComponentIn {y | 0 < u y} a := hx
        simp [dW, nodalPiconeDerivative, indicator_of_notMem hx'])
    have hUR := testIntegral_restrict_of_supported ν hC.measurableSet
      ((hu.continuous_f.mul hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (f := fun x => U x * eigenfunctionClip δ U x)
      (fun x hx => by
        have hx' : x ∈ pathComponentIn {y | 0 < u y} a := hx
        simp [hU_eq x hx, V, nodalClip, indicator_of_mem hx', eigenfunctionClip])
      (fun x hx => by
        have hx' : x ∉ pathComponentIn {y | 0 < u y} a := hx
        simp [V, nodalClip, indicator_of_notMem hx'])
    have hPR := testIntegral_restrict_of_supported ν hC.measurableSet
      ((hp.continuous_f.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (f := fun x => eigenfunctionClip δ U x ^ 2)
      (fun x hx => by
        have hx' : x ∈ pathComponentIn {y | 0 < u y} a := hx
        have hn := (hPos x hx).ne'
        change eigenfunctionClip δ U x ^ 2 = p x * nodalPiconeTest u p a δ x
        simp only [nodalPiconeTest, nodalClip, indicator_of_mem hx', eigenfunctionClip, hU_eq x hx]
        field_simp [hn])
      (fun x hx => by
        have hx' : x ∉ pathComponentIn {y | 0 < u y} a := hx
        simp [W, nodalPiconeTest, nodalClip, indicator_of_notMem hx'])
    exact ⟨⟨hVR.1, hVR.2.trans (by rw [hVEq, hUR.2])⟩,
      ⟨hWR.1, hWR.2.trans (by rw [hWEq, hPR.2])⟩⟩
  have hCompare := eigenvalueOrder_and_quotientGradient_eq_zero_of_picone (ν.restrict C)
    eigenvalue μ U P du dp hU hP hU_meas hMass hMassPos ε (fun n => (hε n).1.le) hLim
    (fun n => (hTests n).1.1) (fun n => (hTests n).2.1)
    (fun n => (hTests n).1.2) (fun n => (hTests n).2.2)
  refine ⟨hCompare.1, fun hEq => ?_⟩
  filter_upwards [hCompare.2 hEq, ae_restrict_mem hC.measurableSet] with x hx hxC
  intro k
  have hk := congrArg (fun z : EuclideanSpace ℝ ι => z k) hx
  have hs : 0 < Real.sqrt (w k) := Real.sqrt_pos.2 (hw k)
  have hFactor : Real.sqrt (w k) * ((1 / p x) * hu.d₁ k x - (u x / p x ^ 2) * hp.d₁ k x) = 0 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hU_eq x hxC, hP_eq x hxC, du, dp,
      weightedAngularGradient_apply, PiLp.zero_apply] at hk
    linear_combination hk
  exact (mul_eq_zero.mp hFactor).resolve_left hs.ne'

end Isomerization
