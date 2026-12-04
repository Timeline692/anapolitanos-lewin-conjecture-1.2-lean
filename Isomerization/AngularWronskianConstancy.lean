import Isomerization.AngularRatioConstancy
import Isomerization.AngularFlowEigenfunctions

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxHeartbeats 1800000 in
/-- A zero angular Wronskian on the part of an open set where the denominator
is positive gives global proportionality of the analytic frame functions.
The sign is chosen for the negative of the positive component function. -/
theorem negativeProportional_on_frames_of_angular_wronskian_ae
    [MeasurableSpace Frames] (ν : Measure Frames) [ν.IsOpenPosMeasure] [OpensMeasurableSpace Frames]
    {s : Set Frames} (hs : IsOpen s) {u p : Frames → ℝ} {eigenvalueU eigenvalueP : ℝ}
    (hu : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueU u)
    (hp : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalueP p)
    (U P : M × M → ℝ) (hU : AnalyticOnNhd ℝ U univ) (hP : AnalyticOnNhd ℝ P univ)
    (hUeq : ∀ W : Frames, u W = U (W.1.val, W.2.val))
    (hPeq : ∀ W : Frames, p W = P (W.1.val, W.2.val))
    (a : Frames) (ha : a ∈ s) (hUa : 0 < u a) (hPa : 0 < p a)
    (hWr : ∀ᵐ W ∂ν.restrict (s ∩ {W | 0 < p W}), ∀ k,
      hu.d₁ k W * p W - u W * hp.d₁ k W = 0) :
    ∃ c : ℝ, c < 0 ∧ ∀ W : Frames, -u W = c * p W := by
  let t := s ∩ {W | 0 < p W}
  have ht : IsOpen t := hs.inter (isOpen_lt continuous_const hp.continuous_f)
  have hat : a ∈ t := ⟨ha, hPa⟩
  have hPos (W : Frames) (hW : W ∈ t) : 0 < P (W.1.val, W.2.val) := by
    rw [← hPeq]
    exact hW.2
  let H : M × M → ℝ := fun Q => -U Q
  have hH : AnalyticOnNhd ℝ H univ := hU.neg
  have hHa : H (a.1.val, a.2.val) < 0 := by
    change -U (a.1.val, a.2.val) < 0
    rw [← hUeq]
    exact neg_neg_of_pos hUa
  have hArc : ∀ᵐ (W : Frames) ∂ν.restrict t, ∀ i : Fin 3,
      HasDerivAt (fun r => H ((coordinatePlaneRotation i r * W.1).val, W.2.val) /
        P ((coordinatePlaneRotation i r * W.1).val, W.2.val)) 0 0 ∧
      HasDerivAt (fun r => H (W.1.val, (coordinatePlaneRotation i r * W.2).val) /
        P (W.1.val, (coordinatePlaneRotation i r * W.2).val)) 0 0 := by
    filter_upwards [ae_restrict_mem ht.measurableSet, hWr] with W hW hDir i
    have hRatio (k : QuadrupoleAngularDirection) :
        HasDerivAt (fun r => -u (quadrupoleAngularFlow k r * W) /
          p (quadrupoleAngularFlow k r * W)) 0 0 := by
      have hpw : p W ≠ 0 := (show 0 < p W from hW.2).ne'
      have hQuot := (hu.first k W).div (hp.first k W)
        (by simpa only [quadrupoleAngularFlow_zero, one_mul] using hpw)
      simp only [quadrupoleAngularFlow_zero, one_mul, hDir k, zero_div] at hQuot
      simpa only [neg_div, neg_zero] using hQuot.neg
    rcases W with ⟨A, B⟩
    constructor
    · simpa only [quadrupoleAngularFlow, Bool.false_eq_true, if_false,
        quadrupoleAverageRotation_coordinate, Prod.mk_mul_mk, one_mul, H, hUeq, hPeq]
        using hRatio (false, Sum.inl i, true)
    · simpa only [quadrupoleAngularFlow, if_true,
        quadrupoleAverageRotation_coordinate, Prod.mk_mul_mk, one_mul, H, hUeq, hPeq]
        using hRatio (true, Sum.inl i, true)
  obtain ⟨c, hc, hEq⟩ := negativeProportional_on_frames_of_angular_quotient_deriv_ae
    ν ht H P hH hP a hat hHa hPos hArc
  refine ⟨c, hc, fun W => ?_⟩
  rw [hUeq W, hPeq W]
  exact hEq W

end Isomerization.SpatialSO3
