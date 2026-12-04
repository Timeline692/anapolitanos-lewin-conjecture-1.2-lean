import Isomerization.ExteriorBallMeanComponent

open MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

/-- A field with a local ball mean, tending to zero and strictly negative
throughout the far exterior, can reach an enlarged obstacle shell from
every strict entrance. The path stays in the original strict sublevel. -/
theorem strict_component_reaches_contact_shell_of_ballMean_far_negative
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Spatial) (r s : ι → ℝ)
    (hrs : ∀ i, r i < s i) {f : Spatial → ℝ}
    (hf : ContinuousOn f (labelledBallExterior c r))
    (hMean : ∀ p ∈ labelledBallExterior c r, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    (hDecay : ∀ ε > 0, ∃ L, ∀ z : Spatial, L ≤ ‖z‖ → |f z| < ε)
    (hFarNegative : ∃ L > 0, ∀ z : Spatial, L ≤ ‖z‖ → f z < 0)
    {θ : ℝ} {x : Spatial} (hx : ∀ i, s i ≤ dist x (c i)) (hxθ : f x < θ) :
    ∃ y, JoinedIn (labelledBallExterior c r ∩ {z | f z < θ}) x y ∧
      (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
  let U := labelledBallExterior c r ∩ {z | f z < θ}
  have hNegativeContact (z : Spatial) (hz : ∀ i, s i ≤ dist z (c i))
      (hzθ : f z < θ) (hzNeg : f z < 0) :
      ∃ y, JoinedIn U z y ∧ (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
    let φ := (f z + min θ 0) / 2
    have hzMin : f z < min θ 0 := lt_min hzθ hzNeg
    have hzφ : f z < φ := by dsimp only [φ]; linarith only [hzMin]
    have hφ : φ < min θ 0 := by dsimp only [φ]; linarith only [hzMin]
    have hφNeg : φ < 0 := hφ.trans_le (min_le_right _ _)
    rcases strict_component_unbounded_or_contact_shell_of_ballMean c r s hrs hf hMean hz hzφ with
      hFar | ⟨y, hy, hySep, hyContact⟩
    · obtain ⟨L, hL⟩ := hDecay (-φ) (neg_pos.mpr hφNeg)
      obtain ⟨y, hy, hyL⟩ := hFar L
      have hyCut : f y < φ := hy.target_mem.2
      have hAbs := abs_lt.mp (hL y hyL)
      exfalso
      linarith only [hyCut, hAbs.1]
    · exact ⟨y, hy.mono (fun _ ht => ⟨ht.1, ht.2.trans (hφ.trans_le (min_le_left _ _))⟩), hySep, hyContact⟩
  by_cases hxNeg : f x < 0
  · exact hNegativeContact x hx hxθ hxNeg
  rcases strict_component_unbounded_or_contact_shell_of_ballMean c r s hrs hf hMean hx hxθ with hFar | hContact
  · obtain ⟨L, hL, hNeg⟩ := hFarNegative
    let B := ∑ i, (‖c i‖ + |s i|)
    have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (abs_nonneg _)
    obtain ⟨z, hz, hzB⟩ := hFar (L + B)
    have hzNeg : f z < 0 := hNeg z ((le_add_of_nonneg_right hB).trans hzB)
    have hzSep (i : ι) : s i ≤ dist z (c i) := by
      have hOne : ‖c i‖ + |s i| ≤ B :=
        Finset.single_le_sum (fun j _ => add_nonneg (norm_nonneg (c j)) (abs_nonneg (s j))) (Finset.mem_univ i)
      have hTri := dist_triangle z (c i) 0
      rw [dist_zero_right, dist_zero_right] at hTri
      linarith only [hOne, hTri, hzB, hL, le_abs_self (s i)]
    obtain ⟨y, hy, hySep, hyContact⟩ := hNegativeContact z hzSep hz.target_mem.2 hzNeg
    exact ⟨y, hz.trans hy, hySep, hyContact⟩
  · exact hContact

end Isomerization
