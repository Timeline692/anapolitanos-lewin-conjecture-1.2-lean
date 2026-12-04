import Isomerization.GroundMixedOctupoleQuadrupoleMoments

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

private def cubicChargeCoordinate (i j k : Fin 3) (x : Spatial) : ℝ :=
  (5 * x i * x j * x k - ‖x‖ ^ 2 *
    ((if j = k then x i else 0) + (if i = k then x j else 0) + (if i = j then x k else 0))) / 2

private theorem continuous_cubicChargeCoordinate (i j k : Fin 3) :
    Continuous (cubicChargeCoordinate i j k) := by
  unfold cubicChargeCoordinate
  have h (l : Fin 3) : Continuous (fun x : Spatial => x l) := (EuclideanSpace.proj l).continuous
  split_ifs <;> fun_prop

private theorem cubicChargeCoordinate_smul (i j k : Fin 3) (c : ℝ) (x : Spatial) (hc : 0 ≤ c) :
    cubicChargeCoordinate i j k (c • x) = c ^ (3 : ℕ) • cubicChargeCoordinate i j k x := by
  simp only [cubicChargeCoordinate, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
  split_ifs <;> ring

set_option maxHeartbeats 5000000 in
/-- All Cartesian coordinates of the physical mixed ground-state cubic
charge tensor are integrable under its independent mixture density. -/
theorem integrable_mixedBodyFrameChargeOctupoleSlice_of_ground
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (r s t : Fin 3) :
    Integrable (fun x : Positions k => (∑ h, α h * fragmentCoefficientDensity u (z h) x) *
      (chargeOctupoleTensor (fragmentPointCharge m ν b) (bodyFrameChargePosition m ν b Z x)).slice r s t) := by
  let f (x : Positions k) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
  let q : FragmentChargeIndex m ν b k → ℝ := fragmentPointCharge m ν b
  let w := bodyFrameChargePosition m ν b Z (k := k)
  have h (i j l : Fin 3) : Integrable (fun x => f x *
      ∑ s, q s * cubicChargeCoordinate i j l (w x s)) := by
    simpa only [smul_eq_mul] using integrable_mixedBodyFrameChargeKernel_of_ground m ν b Z hk hNe u hu z α
      (cubicChargeCoordinate i j l) 3 (continuous_cubicChargeCoordinate i j l) (cubicChargeCoordinate_smul i j l)
  fin_cases r <;> fin_cases s <;> fin_cases t <;> first
    | exact h 0 0 0
    | exact h 1 1 1
    | exact h 2 2 2
    | exact h 0 0 1
    | exact h 0 0 2
    | exact h 0 1 1
    | exact h 1 1 2
    | exact h 0 2 2
    | exact h 1 2 2
    | exact h 0 1 2

end Isomerization
