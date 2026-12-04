import Isomerization.CoulombChargeRotations
import Isomerization.CoulombOctupolePolynomial
import Isomerization.QuadrupoleExactDegreeThree

open Set
open scoped Matrix BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

/-- The actual inverse-sixth permanent coefficient in two independently
rotating finite charge lists has a path-connected strict negative region
when the first nonzero moments are an octupole and a quadrupole. -/
theorem isPathConnected_chargeCrossSum_octupoleQuadrupole
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hQuadSource : chargeQuadrupoleTensor q x = 0)
    (hOctSource : (chargeOctupoleTensor q x).Nonzero)
    (hQuadTarget : chargeQuadrupoleTensor r y ≠ 0) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry p.2 (y j) - toIsometry p.1 (x i)) 5) < 0} := by
  let C := chargeOctupoleTensor q x
  let Q := chargeQuadrupoleTensor r y
  let F := exteriorHomogeneousPotential 3 C.polynomial
  apply isPathConnected_chargeCrossSum_of_exteriorHessian q r x y axis₀ 5 F
  · intro z W
    have hNorm : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have hy' : chargeDipole r (fun j => toIsometry W (y j)) = 0 := by
      rw [chargeDipole_rotate, hy, map_zero]
    rw [chargeCrossSum_quintic_eq_exteriorOctupoleHessian_trace q r x _ z.val
      hNorm hq hr hx hy' hQuadSource, ← chargeOctupoleTensor_polynomial]
  · exact isPathConnected_quadrupoleFrames_exteriorCubic axis₀ Q
      (transpose_chargeQuadrupoleTensor r y) (trace_chargeQuadrupoleTensor r y) hQuadTarget
      (chargeOctupoleTensor_tracefree q x) hOctSource

/-- Swapping the charge lists and reversing the separation direction
gives the other ordered quadrupole–octupole coefficient. -/
theorem isPathConnected_chargeCrossSum_quadrupoleOctupole
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hQuadSource : chargeQuadrupoleTensor q x ≠ 0)
    (hQuadTarget : chargeQuadrupoleTensor r y = 0)
    (hOctTarget : (chargeOctupoleTensor r y).Nonzero) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry p.2 (y j) - toIsometry p.1 (x i)) 5) < 0} := by
  let z : UnitSpatialSphere := ⟨-axis₀.val, by
    have h := axis₀.property
    simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using h⟩
  let A := {p : SpatialSO3 × SpatialSO3 |
    chargeCrossSum r q (fun j i =>
      coulombMultipoleCoeff z.val (toIsometry p.2 (x i) - toIsometry p.1 (y j)) 5) < 0}
  have hA : IsPathConnected A :=
    isPathConnected_chargeCrossSum_octupoleQuadrupole r q y x z hr hq hy hx
      hQuadTarget hOctTarget hQuadSource
  have hPair (U V : SpatialSO3) :
      chargeCrossSum r q (fun j i =>
        coulombMultipoleCoeff z.val (toIsometry U (x i) - toIsometry V (y j)) 5) =
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry V (y j) - toIsometry U (x i)) 5) := by
    rw [chargeCrossSum, chargeCrossSum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only
    rw [mul_comm (r j) (q i)]
    congr 1
    have hNeg := neg_sub (toIsometry V (y j)) (toIsometry U (x i))
    rw [← hNeg]
    change coulombMultipoleCoeff (-axis₀.val) (-(toIsometry V (y j) - toIsometry U (x i))) 5 = _
    simp only [coulombMultipoleCoeff, norm_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hSet : Prod.swap '' A = {p : SpatialSO3 × SpatialSO3 |
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry p.2 (y j) - toIsometry p.1 (x i)) 5) < 0} := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      change chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry w.1 (y j) - toIsometry w.2 (x i)) 5) < 0
      rwa [← hPair w.2 w.1]
    · intro hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      change chargeCrossSum r q (fun j i =>
        coulombMultipoleCoeff z.val (toIsometry p.1 (x i) - toIsometry p.2 (y j)) 5) < 0
      rwa [hPair p.1 p.2]
  exact hSet ▸ hA.image continuous_swap

end Isomerization.SpatialSO3
