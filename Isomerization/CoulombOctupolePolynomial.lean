import Isomerization.CoulombOctupoleHessian
import Isomerization.ExteriorCubicHarmonic

open scoped BigOperators InnerProductSpace Matrix

noncomputable section
namespace Isomerization

private def rankOneOctupoleComponent (x : Spatial) (i j k : Fin 3) : ℝ :=
  (5 * x i * x j * x k - ‖x‖ ^ 2 *
    ((if j = k then x i else 0) + (if i = k then x j else 0) + (if i = j then x k else 0))) / 2

/-- The trace-free symmetric third charge moment, normalized so that
its full contraction is the interior Coulomb multipole polynomial. -/
def chargeOctupoleTensor {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) :
    SpatialSymmetricCubic :=
  let entry (i j k : Fin 3) := ∑ a, q a * rankOneOctupoleComponent (x a) i j k
  ⟨entry 0 0 0, entry 1 1 1, entry 2 2 2, entry 0 0 1, entry 0 0 2, entry 0 1 1,
    entry 1 1 2, entry 0 2 2, entry 1 2 2, entry 0 1 2⟩

private theorem finThree_zero : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
private theorem finThree_one : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
private theorem finThree_two : (⟨2, by decide⟩ : Fin 3) = 2 := rfl

set_option maxHeartbeats 3000000 in
private theorem chargeOctupoleTensor_slice {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (x : ι → Spatial) (i j k : Fin 3) :
    (chargeOctupoleTensor q x).slice i j k = ∑ a, q a * rankOneOctupoleComponent (x a) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [SpatialSymmetricCubic.slice, chargeOctupoleTensor] <;>
    apply Finset.sum_congr rfl <;>
    intro a _ <;>
    apply congrArg (fun v : ℝ => q a * v) <;>
    simp only [finThree_zero, finThree_one, finThree_two] <;>
    norm_num [rankOneOctupoleComponent, Fin.ext_iff] <;>
    ring

private theorem spatial_inner_eq_coords (x y : Spatial) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  change y 0 * x 0 + y 1 * x 1 + y 2 * x 2 = _
  ring

private theorem spatial_norm_sq_eq_coords (x : Spatial) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, spatial_inner_eq_coords]
  ring

/-- Each slice of the physical cubic tensor is traceless. -/
theorem chargeOctupoleTensor_tracefree {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) :
    (chargeOctupoleTensor q x).Tracefree := by
  intro i
  simp only [chargeOctupoleTensor_slice, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  fin_cases i <;>
    simp only [finThree_zero, finThree_one, finThree_two] <;>
    norm_num [rankOneOctupoleComponent, Fin.ext_iff, spatial_norm_sq_eq_coords] <;> ring

/-- The symmetric cubic used for angular geometry agrees with the
interior polynomial used to identify the exact Coulomb coefficient. -/
theorem chargeOctupoleTensor_polynomial {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) :
    (chargeOctupoleTensor q x).polynomial = chargeOctupolarPolynomial q x := by
  funext z
  simp only [SpatialSymmetricCubic.polynomial, SpatialSymmetricCubic.slicePolynomial,
    spatialQuadratic, chargeOctupoleTensor_slice, chargeOctupolarPolynomial]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  norm_num [rankOneOctupoleComponent, rankOneOctupolePolynomial, Fin.ext_iff,
    spatial_norm_sq_eq_coords, spatial_inner_eq_coords]
  ring

end Isomerization
