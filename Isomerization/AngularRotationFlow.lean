import Isomerization.QuadrupoleRotationAverage
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Module

open Filter
open scoped Matrix BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

set_option maxHeartbeats 1600000 in
/-- The rotation about a unit axis is an additive one-parameter subgroup. -/
theorem aboutAxis_add (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (s t : ℝ) : aboutAxis u hu (s + t) = aboutAxis u hu s * aboutAxis u hu t := by
  let P : M := fun i j => u i * u j
  let J : M := !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0]
  have hP : P * P = P := by
    ext i j
    simp only [Matrix.mul_apply, P, Fin.sum_univ_three]
    linear_combination (u i * u j) * hu
  have hJ : J * J = P - 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, P, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [hu]
  have hPJ : P * J = 0 := by
    ext i j
    fin_cases j <;> simp [P, J, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hJP : J * P = 0 := by
    ext i j
    fin_cases i <;> simp [P, J, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  apply Subtype.ext
  change Real.cos (s + t) • (1 : M) + (1 - Real.cos (s + t)) • P + Real.sin (s + t) • J =
    (Real.cos s • (1 : M) + (1 - Real.cos s) • P + Real.sin s • J) *
      (Real.cos t • (1 : M) + (1 - Real.cos t) • P + Real.sin t • J)
  rw [Real.sin_add, Real.cos_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, hP, hPJ, hJP, hJ,
    one_mul, mul_one, smul_zero, smul_sub, add_zero]
  module

/-- Each signed rotation axis in the quadrupole angular average has the
same flow addition law. -/
theorem quadrupoleAverageRotation_add (k : (Fin 3 ⊕ Fin 4) × Bool) (s t : ℝ) :
    quadrupoleAverageRotation k (s + t) =
      quadrupoleAverageRotation k s * quadrupoleAverageRotation k t := by
  rcases k with ⟨k, b⟩
  cases k <;> cases b <;>
    simp only [quadrupoleAverageRotation, Bool.false_eq_true, if_false, if_true, neg_add,
      aboutAxis_add]

end Isomerization.SpatialSO3

namespace Isomerization

/-- Along an additive group flow, the derivative at any time is the
angular derivative at the flowed point. This applies both to a
coefficient and to its first angular derivative in the Haar test. -/
theorem hasDerivAt_leftAngularOrbit_of_origin {G : Type*} [Group G]
    (flow : ℝ → G) (hAdd : ∀ s t, flow (s + t) = flow s * flow t)
    (f df : G → ℝ) (hOrigin : ∀ U, HasDerivAt (fun s => f (flow s * U)) (df U) 0)
    (U : G) (t : ℝ) :
    HasDerivAt (fun s => f (flow s * U)) (df (flow t * U)) t := by
  have hTranslate : HasDerivAt (fun r => f (flow r * (flow t * U)))
      (df (flow t * U)) (t - t) := by simpa only [sub_self] using hOrigin (flow t * U)
  have hComp : HasDerivAt (fun s => f (flow (s - t) * (flow t * U)))
      (df (flow t * U)) t := HasDerivAt.comp_sub_const t t hTranslate
  refine HasDerivAt.congr_of_eventuallyEq hComp (Eventually.of_forall fun s => ?_)
  change f (flow s * U) = f (flow (s - t) * (flow t * U))
  rw [← mul_assoc, ← hAdd, sub_add_cancel]

end Isomerization
