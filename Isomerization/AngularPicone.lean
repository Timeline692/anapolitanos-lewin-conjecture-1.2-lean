import Isomerization.Bridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace

noncomputable section
namespace Isomerization

variable {X V : Type*} [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Cut off the positive eigenfunction a height ε above the nodal boundary. -/
def eigenfunctionClip (ε : ℝ) (u : X → ℝ) (x : X) : ℝ := max (u x - ε) 0

/-- Differential of the clipped eigenfunction off its cutoff level. -/
def eigenfunctionClipGradient (ε : ℝ) (u : X → ℝ) (du : X → V) (x : X) : V :=
  if ε < u x then du x else 0

/-- Differential of the Picone test, namely the square of the clip divided
by the strictly positive reference eigenfunction. -/
def piconeTestGradient (ε : ℝ) (u p : X → ℝ) (du dp : X → V) (x : X) : V :=
  (2 * eigenfunctionClip ε u x / p x) • eigenfunctionClipGradient ε u du x -
    (eigenfunctionClip ε u x ^ 2 / p x ^ 2) • dp x

private def quotientGradient (u p : ℝ) (du dp : V) : V :=
  (1 / p) • du - (u / p ^ 2) • dp

private def clippedPiconeDensity (ε : ℝ) (u p : X → ℝ) (du dp : X → V) (x : X) : ℝ :=
  p x ^ 2 * ‖quotientGradient (eigenfunctionClip ε u x) (p x)
    (eigenfunctionClipGradient ε u du x) (dp x)‖ ^ 2

/-- The two weak eigenfunction tests give the integrated Picone identity
on a positive nodal component. Integrability concerns the two tested
Dirichlet pairings, even when the reference tends to zero at the boundary. -/
private theorem integral_clippedPicone_eq (ν : Measure X) (ε eigenvalue μ : ℝ)
    (u p : X → ℝ) (du dp : X → V) (hp : ∀ x, p x ≠ 0)
    (hDu : Integrable (fun x => ⟪du x, eigenfunctionClipGradient ε u du x⟫_ℝ) ν)
    (hDp : Integrable (fun x => ⟪dp x, piconeTestGradient ε u p du dp x⟫_ℝ) ν)
    (hU : (∫ x, ⟪du x, eigenfunctionClipGradient ε u du x⟫_ℝ ∂ν) =
      eigenvalue * ∫ x, u x * eigenfunctionClip ε u x ∂ν)
    (hP : (∫ x, ⟪dp x, piconeTestGradient ε u p du dp x⟫_ℝ ∂ν) =
      μ * ∫ x, eigenfunctionClip ε u x ^ 2 ∂ν) :
    Integrable (clippedPiconeDensity ε u p du dp) ν ∧
    (∫ x, clippedPiconeDensity ε u p du dp x ∂ν) =
      eigenvalue * (∫ x, u x * eigenfunctionClip ε u x ∂ν) -
        μ * (∫ x, eigenfunctionClip ε u x ^ 2 ∂ν) := by
  have hIdent : clippedPiconeDensity ε u p du dp = fun x =>
      ⟪du x, eigenfunctionClipGradient ε u du x⟫_ℝ -
        ⟪dp x, piconeTestGradient ε u p du dp x⟫_ℝ := by
    funext x
    have hSelf : ⟪du x, eigenfunctionClipGradient ε u du x⟫_ℝ =
        ⟪eigenfunctionClipGradient ε u du x, eigenfunctionClipGradient ε u du x⟫_ℝ := by
      by_cases h : ε < u x <;> simp [eigenfunctionClipGradient, h]
    rw [hSelf, piconeTestGradient]
    simpa only [clippedPiconeDensity, quotientGradient, real_inner_self_eq_norm_sq] using
      (piconePointwise (eigenfunctionClip ε u x) (p x) (hp x)
        (eigenfunctionClipGradient ε u du x) (dp x)).symm
  rw [hIdent]
  exact ⟨hDu.sub hDp, by rw [integral_sub hDu hDp, hU, hP]⟩

/-- The clipped tests force spectral ordering. In the equal-eigenvalue case
Fatou gives vanishing of the quotient differential almost everywhere
without an integrability assumption on the uncut quotient near the nodal
boundary. The measure can be the ambient measure restricted to the component. -/
theorem eigenvalueOrder_and_quotientGradient_eq_zero_of_picone
    (ν : Measure X) (eigenvalue μ : ℝ) (u p : X → ℝ) (du dp : X → V)
    (hu : ∀ x, 0 < u x) (hp : ∀ x, 0 < p x) (hMeas : Measurable u)
    (hMass : Integrable (fun x => u x ^ 2) ν)
    (hMassPos : 0 < ∫ x, u x ^ 2 ∂ν)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hεLim : Tendsto ε atTop (𝓝 0))
    (hDu : ∀ n, Integrable (fun x => ⟪du x, eigenfunctionClipGradient (ε n) u du x⟫_ℝ) ν)
    (hDp : ∀ n, Integrable (fun x => ⟪dp x, piconeTestGradient (ε n) u p du dp x⟫_ℝ) ν)
    (hU : ∀ n, (∫ x, ⟪du x, eigenfunctionClipGradient (ε n) u du x⟫_ℝ ∂ν) =
      eigenvalue * ∫ x, u x * eigenfunctionClip (ε n) u x ∂ν)
    (hP : ∀ n, (∫ x, ⟪dp x, piconeTestGradient (ε n) u p du dp x⟫_ℝ ∂ν) =
      μ * ∫ x, eigenfunctionClip (ε n) u x ^ 2 ∂ν) :
    μ ≤ eigenvalue ∧ (μ = eigenvalue → ∀ᵐ x ∂ν, (1 / p x) • du x - (u x / p x ^ 2) • dp x = 0) := by
  let density n := clippedPiconeDensity (ε n) u p du dp
  have hEq n := integral_clippedPicone_eq ν (ε n) eigenvalue μ u p du dp
    (fun x => (hp x).ne') (hDu n) (hDp n) (hU n) (hP n)
  have hClipLo (n : ℕ) (x : X) : 0 ≤ eigenfunctionClip (ε n) u x := le_max_right _ _
  have hClipHi (n : ℕ) (x : X) : eigenfunctionClip (ε n) u x ≤ u x :=
    max_le (sub_le_self _ (hε n)) (hu x).le
  have hClipMeas (n : ℕ) : Measurable (eigenfunctionClip (ε n) u) :=
    (hMeas.sub measurable_const).max measurable_const
  have hClipLim (x : X) : Tendsto (fun n => eigenfunctionClip (ε n) u x) atTop (𝓝 (u x)) := by
    simpa only [eigenfunctionClip, sub_zero, max_eq_left (hu x).le] using
      ((tendsto_const_nhds (x := u x)).sub hεLim).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hLim₁ : Tendsto (fun n => ∫ x, u x * eigenfunctionClip (ε n) u x ∂ν)
      atTop (𝓝 (∫ x, u x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
    · exact fun n => (hMeas.mul (hClipMeas n)).aestronglyMeasurable
    · exact hMass
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (hu x).le (hClipLo n x)), pow_two]
        exact mul_le_mul_of_nonneg_left (hClipHi n x) (hu x).le
    · exact ae_of_all _ fun x => by simpa only [pow_two] using
        (tendsto_const_nhds (x := u x)).mul (hClipLim x)
  have hLim₂ : Tendsto (fun n => ∫ x, eigenfunctionClip (ε n) u x ^ 2 ∂ν)
      atTop (𝓝 (∫ x, u x ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
    · exact fun n => ((hClipMeas n).pow_const 2).aestronglyMeasurable
    · exact hMass
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hClipLo n x) (hClipHi n x) _
    · exact ae_of_all _ fun x => (hClipLim x).pow 2
  have hDensityNonneg (n : ℕ) (x : X) : 0 ≤ density n x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hDensityLim : Tendsto (fun n => ∫ x, density n x ∂ν)
      atTop (𝓝 ((eigenvalue - μ) * (∫ x, u x ^ 2 ∂ν))) := by
    have h := ((tendsto_const_nhds (x := eigenvalue)).mul hLim₁).sub
      ((tendsto_const_nhds (x := μ)).mul hLim₂)
    rw [sub_mul]
    exact h.congr fun n => (hEq n).2.symm
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hMassPos).mp
    (ge_of_tendsto' hDensityLim fun n => integral_nonneg (hDensityNonneg n))), ?_⟩
  intro hEqual
  rw [hEqual, sub_self, zero_mul] at hDensityLim
  let limitDensity x := p x ^ 2 * ‖quotientGradient (u x) (p x) (du x) (dp x)‖ ^ 2
  have hPoint (x : X) : Tendsto (fun n => density n x) atTop (𝓝 (limitDensity x)) := by
    have hClipGrad : Tendsto (fun n => eigenfunctionClipGradient (ε n) u du x)
        atTop (𝓝 (du x)) := by
      apply tendsto_const_nhds.congr'
      exact (hεLim.eventually (gt_mem_nhds (hu x))).mono fun n hn => by
        simp [eigenfunctionClipGradient, hn]
    have hGrad := ((tendsto_const_nhds (x := (1 / p x : ℝ))).smul hClipGrad).sub
      (((hClipLim x).div_const (p x ^ 2)).smul (tendsto_const_nhds (x := dp x)))
    exact (tendsto_const_nhds (x := p x ^ 2)).mul (hGrad.norm.pow 2)
  have hLIntegralLim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (density n x) ∂ν)
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal hDensityLim).congr fun n =>
        ofReal_integral_eq_lintegral_ofReal (hEq n).1 (ae_of_all _ (hDensityNonneg n))
  have hLIntegralZero : (∫⁻ x, ENNReal.ofReal (limitDensity x) ∂ν) = 0 := by
    apply nonpos_iff_eq_zero.mp
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (density n x)) atTop ∂ν := by
        exact lintegral_congr fun x => (ENNReal.tendsto_ofReal (hPoint x)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (density n x) ∂ν) atTop :=
        lintegral_liminf_le' fun n => (hEq n).1.aemeasurable.ennreal_ofReal
      _ = 0 := hLIntegralLim.liminf_eq
  have hMeasLimit : AEMeasurable (fun x => ENNReal.ofReal (limitDensity x)) ν := by
    have hMeasCut n := (hEq n).1.aemeasurable.ennreal_ofReal
    exact ENNReal.aemeasurable_of_tendsto hMeasCut
      (ae_of_all _ fun x => ENNReal.tendsto_ofReal (hPoint x))
  filter_upwards [(lintegral_eq_zero_iff' hMeasLimit).mp hLIntegralZero] with x hx
  have h := ENNReal.ofReal_eq_zero.mp hx
  have hNorm : ‖quotientGradient (u x) (p x) (du x) (dp x)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right h (sq_pos_of_pos (hp x))
  have hNN := norm_nonneg (quotientGradient (u x) (p x) (du x) (dp x))
  change quotientGradient (u x) (p x) (du x) (dp x) = 0
  exact norm_eq_zero.mp (by nlinarith only [hNorm, hNN])

end Isomerization
