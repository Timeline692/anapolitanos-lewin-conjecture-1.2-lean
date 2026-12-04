import Isomerization.ExteriorHarmonicJet
import Isomerization.QuadraticHarmonicZeros

noncomputable section
namespace Isomerization

/-- The exterior potential of a nonzero quadrupole has a nonzero Hessian at
every nonzero point. -/
theorem exterior_quadraticHessian_ne_zero {a b c d e f : ℝ} {x : Spatial} (hx : x ≠ 0)
    (hNonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    fderiv ℝ (fderiv ℝ (exteriorHomogeneousPotential 2 (spatialQuadratic a b c d e f))) x ≠ 0 := by
  intro hHess
  exact spatialQuadratic_hessian_ne_zero x hNonzero
    (polynomial_zero_jet_of_exteriorHessian_zero 2 hx
      (fun y t _ => spatialQuadratic_smul a b c d e f y t)
      (fun _ _ => (contDiff_spatialQuadratic a b c d e f).contDiffAt) hHess).2.2

end Isomerization
