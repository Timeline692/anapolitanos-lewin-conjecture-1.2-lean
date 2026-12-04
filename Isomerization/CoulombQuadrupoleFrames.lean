import Isomerization.CoulombQuadrupolePolynomial

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

/-- Two independently rotating neutral finite charge lists with vanishing
dipoles and nonzero quadrupoles have path-connected strict attraction at
the actual inverse-fifth permanent coefficient. -/
theorem isPathConnected_chargeCrossSum_quadrupoleQuadrupole
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hSource : chargeQuadrupoleTensor q x ≠ 0) (hTarget : chargeQuadrupoleTensor r y ≠ 0) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      chargeCrossSum q r (fun i j =>
        coulombMultipoleCoeff axis₀.val (toIsometry p.2 (y j) - toIsometry p.1 (x i)) 4) < 0} := by
  apply isPathConnected_chargeCrossSum_of_exteriorHessian q r x y axis₀ 4
    (exteriorHomogeneousPotential 2 (chargeQuadrupolarPolynomial q x))
  · intro z W
    have hNorm : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have hy' : chargeDipole r (fun j => toIsometry W (y j)) = 0 := by
      rw [chargeDipole_rotate, hy, map_zero]
    exact chargeCrossSum_quartic_eq_exteriorSourceHessian_trace q r x _ z.val hNorm hq hr hx hy'
  · exact isPathConnected_quadrupoleFrames_exteriorChargeQuadrupole axis₀ q r x y hSource hTarget

end Isomerization.SpatialSO3
