import Isomerization.SmoothDensity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

private abbrev SpatialL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Positions n))

private theorem derivative_memLp {n : ℕ} {f : Positions n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : Positions n) :
    MemLp (fun x => fderiv ℝ f x v) 2 volume :=
  ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v)

private theorem inner_toLp {n : ℕ} {f g : Positions n → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]
  exact RCLike.inner_apply' (f x) (g x)

/-- Integration by parts for the directional derivative on the smooth L² core. -/
theorem inner_derivative_eq_neg_inner {n : ℕ} {f g : Positions n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (v : Positions n) :
    inner ℂ (derivative_memLp hf hfc v |>.toLp (fun x => fderiv ℝ f x v))
        ((hg.continuous.memLp_of_hasCompactSupport hgc).toLp g) =
      -inner ℂ ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f)
        (derivative_memLp hg hgc v |>.toLp (fun x => fderiv ℝ g x v)) := by
  rw [inner_toLp, inner_toLp]
  let F (x : Positions n) := conj (f x)
  have hF : ContDiff ℝ ∞ F := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf
  have hFc : HasCompactSupport F := hfc.comp_left (map_zero (starRingEnd ℂ))
  have hF' (x : Positions n) : fderiv ℝ F x v = conj (fderiv ℝ f x v) := by
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      ((hf.differentiable (by simp)) x).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv v
  have h1 : Integrable (fun x => fderiv ℝ F x v * g x) volume :=
    Continuous.integrable_of_hasCompactSupport
      (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous)
      ((hFc.fderiv_apply ℝ v).mul_right)
  have h2 : Integrable (fun x => F x * fderiv ℝ g x v) volume :=
    Continuous.integrable_of_hasCompactSupport
      (hF.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))
      hFc.mul_right
  have h3 : Integrable (fun x => F x * g x) volume :=
    (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hFc.mul_right
  have hip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hF.differentiable (by simp)) (hg.differentiable (by simp))
  simp only [hF', F] at hip
  simpa only [neg_neg] using (congrArg Neg.neg hip).symm

/-- Graph of the directional derivative on smooth compactly supported functions. -/
def directionalDerivativeGraph (n : ℕ) (v : Positions n) : Set (SpatialL2 n × SpatialL2 n) :=
  {p | ∃ (f : Positions n → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f),
    p = ((hf.continuous.memLp_of_hasCompactSupport hfc).toLp f,
      (derivative_memLp hf hfc v).toLp (fun x => fderiv ℝ f x v))}

/-- The closure of a directional derivative graph has no nonzero vertical pair. -/
theorem directionalDerivative_closable (n : ℕ) (v : Positions n) (w : SpatialL2 n)
    (hw : ((0 : SpatialL2 n), w) ∈ closure (directionalDerivativeGraph n v)) :
    w = 0 := by
  let S := {g : SpatialL2 n | inner ℂ w g = 0}
  have hS : IsClosed S :=
    isClosed_eq (continuous_inner.comp (continuous_const.prodMk continuous_id)) continuous_const
  suffices hsub : {u : SpatialL2 n | ∃ (g : Positions n → ℂ) (hg : MemLp g 2 volume),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ hg.toLp g = u} ⊆ S from
    (inner_self_eq_zero (𝕜 := ℂ)).mp (closure_minimal hsub hS (dense_smoothCompact_L2 n w))
  rintro _ ⟨g, _, hg, hgc, rfl⟩
  let G : SpatialL2 n := (hg.continuous.memLp_of_hasCompactSupport hgc).toLp g
  let D : SpatialL2 n := (derivative_memLp hg hgc v).toLp (fun x => fderiv ℝ g x v)
  let T := {p : SpatialL2 n × SpatialL2 n | inner ℂ p.2 G = -inner ℂ p.1 D}
  have hT : IsClosed T := isClosed_eq
    (continuous_inner.comp (continuous_snd.prodMk continuous_const))
    (continuous_inner.comp (continuous_fst.prodMk continuous_const)).neg
  have hgraph : directionalDerivativeGraph n v ⊆ T := by
    rintro _ ⟨f, hf, hfc, rfl⟩
    exact inner_derivative_eq_neg_inner hf hfc hg hgc v
  have hv := closure_minimal hgraph hT hw
  change inner ℂ w G = -inner ℂ (0 : SpatialL2 n) D at hv
  simpa [S, G] using hv

end Isomerization
