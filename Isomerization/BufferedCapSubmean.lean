import Isomerization.CapComponentSubmean
import Isomerization.ExteriorBufferedTrialTrace
import Isomerization.SpatialBallSubmean

open Set Metric MeasureTheory
open scoped Matrix

noncomputable section
namespace Isomerization

/-- The centered half-radius ball stays in the open exterior once the
reference radius is chosen strictly beyond the exterior boundary. -/
theorem closedBall_halfNorm_subset_exterior {R S : ℝ} (hRS : R < S)
    {x : Spatial} (hx : 2 * S ≤ ‖x‖) :
    closedBall x (‖x‖ / 2) ⊆ {y : Spatial | R < ‖y‖} := by
  intro y hy
  have hDist : dist x y ≤ ‖x‖ / 2 := by
    rw [dist_comm]
    exact mem_closedBall.mp hy
  have hNorm : ‖x‖ - ‖y‖ ≤ dist x y := by
    simpa only [dist_eq_norm] using norm_sub_norm_le x y
  change R < ‖y‖
  linarith only [hRS, hx, hDist, hNorm]

/-- The ball submean inequality for the component cutoff, obtained from
the three-dimensional smooth inequality and uniform smoothing. -/
theorem capComponentPositivePart_ball_submean
    {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {O : Set Spatial} (hO : IsOpen O) {realize : Spatial → X} (hRealize : ContinuousOn realize O)
    {U : Set X} (hU : IsOpen U) (a : X) {g : Spatial → ℝ} (hG : ContDiffOn ℝ 2 g O)
    (hOutside : ∀ y ∈ O, realize y ∉ U → g y < 0)
    (hTrace : ∀ y ∈ O, 0 ≤ (spatialHessianMatrix g y).trace)
    {c : Spatial} {ρ : ℝ} (hρ : 0 < ρ) (hBall : closedBall c ρ ⊆ O) :
    let u := capComponentCutoff O realize U a (fun t => max t 0) g
    IntegrableOn u (ball c ρ) ∧
      (volume : Measure Spatial).real (ball c ρ) * u c ≤ ∫ y in ball c ρ, u y :=
  capComponentPositivePart_ball_submean_of_smooth hO hRealize hU a hG hOutside hTrace
    volume hBall (fun f hf hF =>
      spatial_ball_submean_of_contDiffOn f hO hf c ρ hρ hBall
        (fun x hx => hF x (hBall (ball_subset_closedBall hx))))

/-- The negative part of the buffered exterior trial, restricted to the
physical component, satisfies the ball submean inequality beyond any
radius on which the buffered trace is nonpositive. -/
theorem bufferedExteriorTrial_component_ball_submean
    {X H : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (realize : Spatial → X) {E : X → ℝ} (hE : Continuous E) (D : ℝ) (a : X)
    (P : Spatial → ℝ) (Z : Spatial → H) (C α R : ℝ)
    (hα : 0 < α) (hR : 0 ≤ R)
    (hP : ContDiffOn ℝ 2 P {x | x ≠ 0}) (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0})
    (hTrace : ∀ x, R < ‖x‖ → (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace ≤ 0)
    {c : Spatial} {ρ : ℝ} (hρ : 0 < ρ) :
    let O := {y : Spatial | R < ‖y‖}
    let U := {q : X | E q < D}
    let g (y : Spatial) := -bufferedExteriorTrial P Z C α y
    ContinuousOn realize O →
    (∀ y ∈ O, E (realize y) - D ≤ bufferedExteriorTrial P Z C 0 y) →
    closedBall c ρ ⊆ O →
    let u := capComponentCutoff O realize U a (fun t => max t 0) g
    IntegrableOn u (ball c ρ) ∧
      (volume : Measure Spatial).real (ball c ρ) * u c ≤ ∫ y in ball c ρ, u y := by
  intro O U g hRealize hUpper hBall
  have hOpen : IsOpen O := isOpen_lt continuous_const continuous_norm
  have hU : IsOpen U := isOpen_lt hE continuous_const
  have hNorm (y : Spatial) (hy : y ∈ O) : 0 < ‖y‖ := hR.trans_lt hy
  have hF := contDiffOn_bufferedExteriorTrial P Z C α hP hZ
  have hG : ContDiffOn ℝ 2 g O := hF.neg.mono (fun y hy => norm_pos_iff.mp (hNorm y hy))
  have hOutside (y : Spatial) (hy : y ∈ O) (hyU : realize y ∉ U) : g y < 0 := by
    have hJ := (sub_nonneg.mpr (le_of_not_gt (show ¬ E (realize y) < D from hyU))).trans
      (hUpper y hy)
    have hBuffer : 0 < α / ‖y‖ ^ (6 : ℕ) := div_pos hα (pow_pos (hNorm y hy) _)
    rw [bufferedExteriorTrial_apply, zero_div, add_zero] at hJ
    change -bufferedExteriorTrial P Z C α y < 0
    rw [bufferedExteriorTrial_apply]
    linarith only [hJ, hBuffer]
  have hPosTrace (y : Spatial) (hy : y ∈ O) : 0 ≤ (spatialHessianMatrix g y).trace := by
    have hf := hF.contDiffAt (isOpen_ne.mem_nhds (norm_pos_iff.mp (hNorm y hy)))
    have hEq : (spatialHessianMatrix g y).trace =
        -(spatialHessianMatrix (bufferedExteriorTrial P Z C α) y).trace := by
      simpa only [g, neg_mul, one_mul] using trace_spatialHessianMatrix_const_mul hf (-1)
    rw [hEq]
    exact neg_nonneg.mpr (hTrace y hy)
  exact capComponentPositivePart_ball_submean hOpen hRealize hU a hG hOutside hPosTrace hρ hBall

end Isomerization
