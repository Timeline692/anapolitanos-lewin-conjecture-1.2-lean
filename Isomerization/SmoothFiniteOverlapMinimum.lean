import Isomerization.FiniteOverlapAmplitudeConvergence
import Isomerization.SmoothPositivePart
import Mathlib.Analysis.SpecialFunctions.Sqrt

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

private def smoothLowerMin (δ a b : ℝ) : ℝ :=
  (a + b - √((a - b) ^ 2 + δ ^ 2)) / 2

private theorem abs_le_sqrt_add_sq (t δ : ℝ) : |t| ≤ √(t ^ 2 + δ ^ 2) := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  rw [sq_abs, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (sq_nonneg δ)

private theorem smoothLowerMin_bounds {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    smoothLowerMin δ a b ≤ min a b ∧ min a b ≤ smoothLowerMin δ a b + δ := by
  have hlo := abs_le_sqrt_add_sq (a - b) δ
  have hhi : √((a - b) ^ 2 + δ ^ 2) ≤ |a - b| + δ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (abs_nonneg _) hδ.le)).1
    rw [Real.sq_sqrt (by positivity), add_sq, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (a - b)) hδ.le]
  unfold smoothLowerMin
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlo hhi
    rw [min_eq_left h]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
    rw [min_eq_right h]
    constructor <;> linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem contDiff_smoothLowerMin {δ : ℝ} (hδ : 0 < δ) {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => smoothLowerMin δ (f x) (g x)) :=
  ((hf.add hg).sub ((((hf.sub hg).pow 2).add contDiff_const).sqrt fun x =>
    (add_pos_of_nonneg_of_pos (sq_nonneg (f x - g x)) (sq_pos_of_pos hδ)).ne')).div_const 2

private theorem norm_fderiv_smoothLowerMin_le {δ : ℝ} (hδ : 0 < δ) {f g : X → ℝ}
    {x : X} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : X) :
    ‖fderiv ℝ (fun y => smoothLowerMin δ (f y) (g y)) x v‖ ≤
      ‖fderiv ℝ f x v‖ + ‖fderiv ℝ g x v‖ := by
  let t := f x - g x
  let r := √(t ^ 2 + δ ^ 2)
  have hQPos : 0 < t ^ 2 + δ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)
  have hr : 0 < r := Real.sqrt_pos.2 hQPos
  have htr : |t| ≤ r := abs_le_sqrt_add_sq t δ
  let q : X → ℝ := fun y => (f y - g y) ^ 2 + δ ^ 2
  have hq := ((hf.hasFDerivAt.sub hg.hasFDerivAt).pow 2).add_const (δ ^ 2)
  have hs := (Real.hasDerivAt_sqrt hQPos.ne').comp_hasFDerivAt x hq
  have hm := ((hf.hasFDerivAt.add hg.hasFDerivAt).sub hs).const_smul (2 : ℝ)⁻¹
  have hmFun : (fun y => (2 : ℝ)⁻¹ • ((f y + g y) - √(q y))) =
      (fun y => smoothLowerMin δ (f y) (g y)) := by
    funext y
    simp only [q, smoothLowerMin, smul_eq_mul, div_eq_inv_mul]
  change HasFDerivAt (fun y => (2 : ℝ)⁻¹ • ((f y + g y) - √(q y))) _ x at hm
  rw [hmFun] at hm
  have hder := DFunLike.congr_fun hm.fderiv v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.sub_apply] at hder
  change fderiv ℝ (fun y => smoothLowerMin δ (f y) (g y)) x v =
      (2 : ℝ)⁻¹ * (fderiv ℝ f x v + fderiv ℝ g x v -
        1 / (2 * r) * (2 * t * (fderiv ℝ f x v - fderiv ℝ g x v))) at hder
  have hform : fderiv ℝ (fun y => smoothLowerMin δ (f y) (g y)) x v =
      ((1 - t / r) / 2) * fderiv ℝ f x v + ((1 + t / r) / 2) * fderiv ℝ g x v := by
    rw [hder]
    field_simp [hr.ne']
    ring
  have hdiv : |t / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_le_one hr).2 htr
  have hCL : (1 - t / r) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
    constructor <;> linarith
  have hCR : (1 + t / r) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
    constructor <;> linarith
  rw [hform]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Real.norm_of_nonneg hCL.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hCL.2
  · rw [norm_mul, Real.norm_of_nonneg hCR.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hCR.2

private theorem exists_smooth_lower_finset_min {ι : Type*}
    (T : Finset ι) (hT : T.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, g x ≤ T.inf' hT (fun i => f i x) ∧
        T.inf' hT (fun i => f i x) ≤ g x + (T.card : ℝ) * δ) ∧
      (∀ x v, ‖fderiv ℝ g x v‖ ≤ ∑ i ∈ T, ‖fderiv ℝ (f i) x v‖) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert i T hi ih =>
    have hfi := hf i (Finset.mem_insert_self i T)
    by_cases h : T.Nonempty
    · obtain ⟨g, hg, hgval, hgder⟩ := ih h (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      refine ⟨fun x => smoothLowerMin δ (f i x) (g x), contDiff_smoothLowerMin hδ hfi hg,
        fun x => ?_, fun x v => ?_⟩
      · rw [Finset.inf'_insert h]
        change smoothLowerMin δ (f i x) (g x) ≤ min (f i x) (T.inf' h (fun j => f j x)) ∧
          min (f i x) (T.inf' h (fun j => f j x)) ≤
            smoothLowerMin δ (f i x) (g x) + ((insert i T).card : ℝ) * δ
        obtain ⟨hpairlo, hpairhi⟩ := smoothLowerMin_bounds hδ (f i x) (g x)
        refine ⟨hpairlo.trans (min_le_min le_rfl (hgval x).1), ?_⟩
        have h₀ : 0 ≤ (T.card : ℝ) * δ := by positivity
        have h₁ := min_le_min (le_add_of_nonneg_right (a := f i x) h₀) (hgval x).2
        rw [min_add_add_right] at h₁
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        linarith
      · rw [Finset.sum_insert hi]
        exact (norm_fderiv_smoothLowerMin_le hδ (hfi.differentiable (by simp) x)
          (hg.differentiable (by simp) x) v).trans (add_le_add_left (hgder x v) _)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨f i, hfi, fun x => ?_, fun x v => ?_⟩
      · simpa using hδ.le
      · simp

private theorem contDiff_smoothPositivePart_top (δ : ℝ) :
    ContDiff ℝ ∞ (smoothPositivePart δ) := by
  have h : ContDiff ℝ (∞ + 1) (smoothPositivePart δ) := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hasDerivAt_smoothPositivePart δ x).differentiableAt,
      by simp, ?_⟩
    have heq : deriv (smoothPositivePart δ) = fun x => Real.smoothTransition (x / δ) :=
      funext fun x => (hasDerivAt_smoothPositivePart δ x).deriv
    rw [heq]
    exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  simpa using h

private theorem smoothPositivePart_nonneg {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ smoothPositivePart δ x := by
  rcases le_total 0 x with hx | hx
  · exact intervalIntegral.integral_nonneg_of_forall hx (fun _ => Real.smoothTransition.nonneg _)
  · rw [smoothPositivePart_eq_zero_of_nonpos hδ hx]

/-- A smooth lower approximation to a nonnegative finite minimum. The
approximation retains the exact zero set inclusion and a uniform directional
derivative bound in terms of the inputs. -/
theorem exists_smooth_nonnegative_finset_min_approx {ι : Type*}
    (T : Finset ι) (hT : T.Nonempty) (f : ι → X → ℝ)
    (hf : ∀ i ∈ T, ContDiff ℝ ∞ (f i)) (hf₀ : ∀ i ∈ T, ∀ x, 0 ≤ f i x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : X → ℝ, ContDiff ℝ ∞ d ∧
      (∀ x, 0 ≤ d x ∧ d x ≤ T.inf' hT (fun i => f i x) ∧
        T.inf' hT (fun i => f i x) ≤ d x + ((T.card : ℝ) + 1) * δ) ∧
      (∀ x v, ‖fderiv ℝ d x v‖ ≤ ∑ i ∈ T, ‖fderiv ℝ (f i) x v‖) := by
  obtain ⟨g, hg, hgval, hgder⟩ := exists_smooth_lower_finset_min T hT f hf hδ
  refine ⟨fun x => smoothPositivePart δ (g x), (contDiff_smoothPositivePart_top δ).comp hg,
    fun x => ?_, fun x v => ?_⟩
  · have hinf : 0 ≤ T.inf' hT (fun i => f i x) :=
      Finset.le_inf' _ _ fun i hi => hf₀ i hi x
    have hle := smoothPositivePart_bounds hδ (g x)
    refine ⟨smoothPositivePart_nonneg hδ _, hle.1.trans (max_le (hgval x).1 hinf), ?_⟩
    have hgap := (le_max_left (g x) 0).trans hle.2
    linarith [(hgval x).2]
  · have hG := (hg.differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ (smoothPositivePart δ ∘ g) x v‖ ≤ _
    rw [(hasDerivAt_smoothPositivePart δ (g x) |>.comp_hasFDerivAt x hG).fderiv,
      ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hgder x v)

/-- Approximate the actual finite-translate overlap from below. Each
translated numerator remains supported inside its original cutoff. -/
theorem exists_smooth_finiteTranslateOverlap_approx {n : ℕ}
    (T : Finset (Positions n)) (hT : T.Nonempty) (a : Positions n → ℝ)
    (ha : ContDiff ℝ ∞ a) (ha₀ : ∀ x, 0 ≤ a x) (hac : HasCompactSupport a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : Positions n → ℝ, ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧
      (∀ x, 0 ≤ d x ∧ d x ≤ finiteTranslateOverlap T hT a x ∧
        finiteTranslateOverlap T hT a x ≤ d x + ((T.card : ℝ) + 1) * δ) ∧
      (∀ s ∈ T, ∀ x, d (x - s) ≤ a x) ∧
      (∀ x v, ‖fderiv ℝ d x v‖ ≤ ∑ s ∈ T, ‖fderiv ℝ a (x + s) v‖) := by
  let f (s x : Positions n) := a (x + s)
  obtain ⟨d, hd, hdval, hdder⟩ :=
    exists_smooth_nonnegative_finset_min_approx T hT f
      (fun s _ => ha.comp (contDiff_id.add contDiff_const)) (fun s _ x => ha₀ (x + s)) hδ
  have hOrder (s : Positions n) (hs : s ∈ T) (x : Positions n) : d x ≤ a (x + s) :=
    (hdval x).2.1.trans (Finset.inf'_le (fun j => f j x) hs)
  obtain ⟨s₀, hs₀⟩ := hT
  have hComp : HasCompactSupport (f s₀) := hac.comp_homeomorph (Homeomorph.addRight s₀)
  have hdc : HasCompactSupport d := hComp.mono fun x hdx hfx =>
    hdx (le_antisymm ((hOrder s₀ hs₀ x).trans_eq hfx) (hdval x).1)
  refine ⟨d, hd, hdc, hdval, fun s hs x => ?_, fun x v => ?_⟩
  · simpa only [sub_add_cancel] using hOrder s hs (x - s)
  · have hDer (s : Positions n) : fderiv ℝ (f s) x = fderiv ℝ a (x + s) := by
      have hShift := (hasFDerivAt_id (𝕜 := ℝ) x).add_const s
      have h := ((ha.differentiable (by simp) (x + s)).hasFDerivAt.comp x hShift).fderiv
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_id] using h
    simpa only [hDer] using hdder x v

end Isomerization
