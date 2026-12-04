import Isomerization.FragmentTranslationKineticGradient
import Isomerization.FragmentTranslationKineticQuadraticJet

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The pointwise squared weak-gradient and mass weight used to dominate
derivatives of the transported kinetic energy. -/
def fragmentTranslationKineticGraphWeight (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (x : Positions n) : ℝ :=
  (∑ k : Fin 3, ‖u.val (s, some (i, k)) x‖ ^ 2) + ‖u.val (s, none) x‖ ^ 2 / 4

theorem integrable_fragmentTranslationKineticGraphWeight (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) : Integrable (fragmentTranslationKineticGraphWeight u s i) :=
  (integrable_finset_sum Finset.univ fun k _ => spinorL2_integrable_norm_sq
    (u.val (s, some (i, k)))).add ((spinorL2_integrable_norm_sq (u.val (s, none))).div_const 4)

private theorem norm_sq_spatial_parts (v : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 fun k => (v k).re : Spatial)‖ ^ 2 +
      ‖(WithLp.toLp 2 fun k => (v k).im : Spatial)‖ ^ 2 =
    ∑ k : Fin 3, ‖v k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The exact kinetic graph weight splits into the two real quadratics. -/
theorem fragmentTranslationKineticGraphWeight_eq_real_add_imag
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n) :
    let d := fun k : Fin 3 => u.val (s, some (i, k)) x
    let b := u.val (s, none) x
    (‖(WithLp.toLp 2 fun k => (d k).re : Spatial)‖ ^ 2 + |b.re / 2| ^ 2) +
      (‖(WithLp.toLp 2 fun k => (d k).im : Spatial)‖ ^ 2 + |b.im / 2| ^ 2) =
      fragmentTranslationKineticGraphWeight u s i x := by
  intro d b
  rw [fragmentTranslationKineticGraphWeight]
  have hRaw := norm_sq_spatial_parts d
  have hMass : |b.re / 2| ^ 2 + |b.im / 2| ^ 2 = ‖b‖ ^ 2 / 4 := by
    rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    ring
  exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) hRaw hMass)

/-- The real and imaginary parts of the transported weak gradient are
affine functions of the spatial log-Jacobian gradient. -/
theorem fragmentTranslationClosedMetricDensity_eq_kineticQuadratic
    (r : ℝ) (c y : ι → Spatial) (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (x : Positions n) :
    let d := fun k : Fin 3 => u.val (s, some (i, k)) x
    let b := u.val (s, none) x
    let M := fragmentTranslationKineticMetric r c y (x i)
    let G := fragmentTranslationLogGradient r c y (x i)
    fragmentTranslationClosedMetricDensity r c y u s i x =
      fragmentTranslationKineticQuadratic M ((WithLp.toLp 2 fun k => (d k).re) - (b.re / 2) • G) +
      fragmentTranslationKineticQuadratic M ((WithLp.toLp 2 fun k => (d k).im) - (b.im / 2) • G) := by
  intro d b M G
  let Z := fragmentTranslationReferenceJet r c y u s i x
  have hR : (WithLp.toLp 2 fun k => (Z k).re : Spatial) =
      (WithLp.toLp 2 fun k => (d k).re) - (b.re / 2) • G := by
    apply PiLp.ext
    intro k
    simp only [Z, fragmentTranslationReferenceJet, d, b, G, fragmentTranslationLogGradient,
      PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, Complex.sub_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul]
    ring
  have hI : (WithLp.toLp 2 fun k => (Z k).im : Spatial) =
      (WithLp.toLp 2 fun k => (d k).im) - (b.im / 2) • G := by
    apply PiLp.ext
    intro k
    simp only [Z, fragmentTranslationReferenceJet, d, b, G, fragmentTranslationLogGradient,
      PiLp.toLp_apply, PiLp.sub_apply, PiLp.smul_apply, Complex.sub_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul]
    ring
  change fragmentTranslationKineticQuadratic M (WithLp.toLp 2 fun k => (Z k).re) +
    fragmentTranslationKineticQuadratic M (WithLp.toLp 2 fun k => (Z k).im) = _
  rw [hR, hI]

end Isomerization
