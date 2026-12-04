import Isomerization.ExteriorComponentDescent
import Isomerization.SpatialHessianMatrix
import Mathlib.Analysis.Calculus.DerivativeTest

open Set Filter
open scoped Topology Matrix

noncomputable section
namespace Isomerization

/-- The second derivative along an affine line evaluates the Hessian
twice in its direction. -/
theorem secondDeriv_affineLine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (v : V) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  let γ (t : ℝ) := x + t • v
  let g := f ∘ γ
  let D (t : ℝ) := fderiv ℝ f (γ t) v
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [γ, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hγ₀ : γ 0 = x := by simp [γ]
  have hCont : Tendsto γ (𝓝 0) (𝓝 x) :=
    hγ₀ ▸ (hγ 0).continuousAt
  have hDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hEq : deriv g =ᶠ[𝓝 0] D := by
    filter_upwards [hCont.eventually hDiff] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  have hFD : DifferentiableAt ℝ (fderiv ℝ f) (γ 0) := by
    rw [hγ₀]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hD : HasDerivAt D (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h := hFD.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)
    simpa only [D, hγ₀, ContinuousLinearMap.map_zero, add_zero] using
      h.clm_apply (hasDerivAt_const 0 v)
  exact hEq.deriv_eq.trans hD.deriv

/-- A twice differentiable local minimum has nonnegative second
variation in every displacement direction. -/
theorem twice_fderiv_nonneg_of_isLocalMin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (hMin : IsLocalMin f x) (v : V) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let γ (t : ℝ) := x + t • v
  let g := f ∘ γ
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ₀ : γ 0 = x := by simp [γ]
  have hAt : IsLocalMin f (γ 0) := by rw [hγ₀]; exact hMin
  have hgMin : IsLocalMin g 0 := hAt.comp_continuous hγ.continuousAt
  have hgCont : ContinuousAt g 0 := by
    have h : ContinuousAt f (γ 0) := by rw [hγ₀]; exact hf.continuousAt
    exact h.comp hγ.continuousAt
  change 0 ≤ fderiv ℝ (fderiv ℝ f) x v v
  rw [← secondDeriv_affineLine hf v]
  change 0 ≤ deriv (deriv g) 0
  by_contra! hn
  have hgMax := isLocalMax_of_deriv_deriv_neg hn hgMin.deriv_eq_zero hgCont
  have hConst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hgMin, hgMax] with t hLower hUpper
    exact le_antisymm hUpper hLower
  have hDConst : deriv (fun _ : ℝ => g 0) = fun _ => 0 := by
    funext t
    exact deriv_const t _
  have hSecond := hConst.deriv.deriv_eq
  rw [hDConst, deriv_const] at hSecond
  exact (ne_of_lt hn) hSecond

/-- The spatial Hessian has nonnegative trace at a twice differentiable
local minimum. -/
theorem trace_spatialHessian_nonneg_of_isLocalMin {f : Spatial → ℝ} {x : Spatial}
    (hf : ContDiffAt ℝ 2 f x) (hMin : IsLocalMin f x) :
    0 ≤ (spatialHessianMatrix f x).trace := by
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun i _ =>
    twice_fderiv_nonneg_of_isLocalMin hf hMin (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- The negative-trace condition gives the inward sphere crossing for a
smooth exterior trial function. -/
theorem strictlySuperharmonic_exteriorComponent_reaches_sphere
    {s ρ h : ℝ} {f : Spatial → ℝ} {a : Spatial}
    (hf : ContDiffOn ℝ 2 f {y | s < ‖y‖})
    (hTrace : ∀ y, s < ‖y‖ → (spatialHessianMatrix f y).trace < 0)
    (hOutside : ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → h ≤ f y)
    (hsρ : s < ρ) (hρa : ρ < ‖a‖) (ha : f a < h) :
    ∃ y, ‖y‖ = ρ ∧ JoinedIn ({z | s < ‖z‖} ∩ {z | f z < h}) a y := by
  have hOpen : IsOpen {y : Spatial | s < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hMin (y : Spatial) (hy : s < dist y 0) : ¬ IsLocalMin f y := by
    have hym : s < ‖y‖ := by simpa only [dist_zero_right] using hy
    intro hl
    exact (hTrace y hym).not_ge
      (trace_spatialHessian_nonneg_of_isLocalMin (hf.contDiffAt (hOpen.mem_nhds hym)) hl)
  simpa only [dist_zero_right] using strict_exteriorComponent_reaches_sphere (x := (0 : Spatial))
    (by simpa only [dist_zero_right] using hf.continuousOn) hMin
    (by simpa only [dist_zero_right] using hOutside) hsρ
    (by simpa only [dist_zero_right] using hρa) ha

/-- An exterior buffered trial path gives a path in the physical strict
sublevel and a quantitative margin on the target sphere. -/
theorem strictlySuperharmonic_bufferedTrial_reaches_energy_sphere
    {X : Type*} [TopologicalSpace X] (realize : Spatial → X) (E : X → ℝ)
    {s ρ h D α : ℝ} {J : Spatial → ℝ} {a : Spatial}
    (hRealize : ContinuousOn realize {y | s < ‖y‖})
    (hUpper : ∀ y, s < ‖y‖ → E (realize y) - D ≤ J y)
    (hα : 0 < α) (hh : h ≤ 0) (hsρ : s < ρ) (hρa : ρ < ‖a‖) :
    let F (y : Spatial) := J y + α / ‖y‖ ^ 6
    ContDiffOn ℝ 2 F {y | s < ‖y‖} →
    (∀ y, s < ‖y‖ → (spatialHessianMatrix F y).trace < 0) →
    (∃ R : ℝ, ∀ y, R ≤ ‖y‖ → h ≤ F y) →
    F a < h →
    ∃ b, ‖b‖ = ρ ∧ E (realize b) - D ≤ -(α / ρ ^ 6) ∧
      JoinedIn {z | E z < D} (realize a) (realize b) := by
  intro F hF hTrace hOutside hEntry
  obtain ⟨b, hb, hPath⟩ := strictlySuperharmonic_exteriorComponent_reaches_sphere
    hF hTrace hOutside hsρ hρa hEntry
  have hfb : J b + α / ρ ^ 6 < h := by
    have hb' : F b < h := hPath.mem.2.2
    change J b + α / ‖b‖ ^ 6 < h at hb'
    rwa [hb] at hb'
  refine ⟨b, hb, ?_, ?_⟩
  · linarith only [hUpper b (hb.symm ▸ hsρ), hfb, hh]
  · refine (hPath.map_continuousOn (hRealize.mono inter_subset_left)).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    change E (realize y) < D
    have hyF : J y + α / ‖y‖ ^ 6 < h := hy.2
    have hPenalty : 0 ≤ α / ‖y‖ ^ 6 := div_nonneg hα.le (pow_nonneg (norm_nonneg _) _)
    exact by linarith only [hUpper y hy.1, hyF, hPenalty, hh]

end Isomerization
