import Isomerization.FragmentTranslationKineticDensityLine

open Set MeasureTheory
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} {n : ℕ}

def fragmentTranslationCoreExterior (r : ℝ) (c : ι → Spatial) (i : Fin n) :
    Set (Positions n) := {x | ∀ a, r / 8 ≤ dist (x i) (c a)}

theorem isClosed_fragmentTranslationCoreExterior (r : ℝ) (c : ι → Spatial) (i : Fin n) :
    IsClosed (fragmentTranslationCoreExterior r c i) := by
  have hSet : fragmentTranslationCoreExterior r c i =
      ⋂ a, {x : Positions n | r / 8 ≤ dist (x i) (c a)} := by
    ext x
    simp only [fragmentTranslationCoreExterior, mem_iInter, mem_setOf_eq]
  rw [hSet]
  exact isClosed_iInter fun a => isClosed_le continuous_const ((continuous_apply i).dist continuous_const)

theorem fragmentTranslationKineticGraphWeight_nonneg (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (x : Positions n) :
    0 ≤ fragmentTranslationKineticGraphWeight u s i x := by
  unfold fragmentTranslationKineticGraphWeight
  positivity

/-- The contribution of all electron graph weights outside their rigid cores. -/
def closedFragmentTranslationKineticExteriorWeight (r : ℝ) (c : ι → Spatial)
    (u : sobolevGraphClosure n) : ℝ :=
  ∑ s : Spins n, ∑ i : Fin n, ∫ x in fragmentTranslationCoreExterior r c i,
    fragmentTranslationKineticGraphWeight u s i x

theorem closedFragmentTranslationKineticExteriorWeight_nonneg (r : ℝ) (c : ι → Spatial)
    (u : sobolevGraphClosure n) :
    0 ≤ closedFragmentTranslationKineticExteriorWeight r c u :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg (fragmentTranslationKineticGraphWeight_nonneg u s i)

variable [Fintype ι]

private theorem fragmentTranslationLogGradient_eq_zero_on_core (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a : ι) (z : Spatial) (hz : dist z (c a) < r / 8) :
    fragmentTranslationLogGradient r c y z = 0 := by
  apply PiLp.ext
  intro k
  simpa only [fragmentTranslationLogJacobianSpatialJet, fragmentTranslationLogGradient,
    fragmentTranslationSingleJacobian, zero_smul, add_zero, PiLp.toLp_apply, PiLp.zero_apply] using
    fragmentTranslationLogJacobianSpatialJet_eq_zero_on_core r hr c y 0 hSep a z
      (EuclideanSpace.single k 1) hz 0

/-- In a rigid core the kinetic density is independent of every fragment
displacement, for any representative of the reference weak jet. -/
theorem fragmentTranslationClosedMetricDensity_eq_on_core (r : ℝ) (hr : 0 < r)
    (c y y' : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n)
    (a : ι) (hx : dist (x i) (c a) < r / 8) :
    fragmentTranslationClosedMetricDensity r c y u s i x =
      fragmentTranslationClosedMetricDensity r c y' u s i x := by
  have hM (v : ι → Spatial) : fragmentTranslationKineticMetric r c v (x i) = 1 :=
    fragmentTranslationKineticMetric_eq_one_on_core r hr c v hSep a (x i) hx
  have hG (v : ι → Spatial) : fragmentTranslationLogGradient r c v (x i) = 0 :=
    fragmentTranslationLogGradient_eq_zero_on_core r hr c v hSep a (x i) hx
  simp only [fragmentTranslationClosedMetricDensity_eq_kineticQuadratic, hM, hG, smul_zero, sub_zero]

/-- Both displacement derivatives of the density vanish wherever the
electron is in a rigid core. -/
theorem fragmentTranslationClosedMetricDensity_derivatives_eq_zero_on_core (r : ℝ) (hr : 0 < r)
    (c y h : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n)
    (hx : x ∉ fragmentTranslationCoreExterior r c i) (t : ℝ) :
    let F := fun v : ℝ => fragmentTranslationClosedMetricDensity r c (y + v • h) u s i x
    deriv F t = 0 ∧ deriv (deriv F) t = 0 := by
  classical
  change ¬ ∀ a, r / 8 ≤ dist (x i) (c a) at hx
  obtain ⟨a, ha⟩ := not_forall.mp hx
  intro F
  have hF : F = fun _ => fragmentTranslationClosedMetricDensity r c y u s i x :=
    funext fun v => fragmentTranslationClosedMetricDensity_eq_on_core r hr c (y + v • h) y hSep
      u s i x a (lt_of_not_ge ha)
  simp [hF]

end Isomerization
