import Isomerization.ExteriorBallMeanFastDecay

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem contact_shell_of_joinedIn_of_near
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Spatial) (s : ι → ℝ)
    {U : Set Spatial} {x z : Spatial} (h : JoinedIn U x z)
    (hx : ∀ i, s i ≤ dist x (c i)) {j : ι} (hz : dist z (c j) < s j) :
    ∃ y, JoinedIn U x y ∧ (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
  let d (y : Spatial) := (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun k => dist y (c k) - s k)
  have hd : Continuous d := Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ =>
    (continuous_id.dist continuous_const).sub continuous_const
  have hdx : 0 ≤ d x := (Finset.le_inf'_iff _ _).mpr fun k _ => sub_nonneg.mpr (hx k)
  have hdz : d z < 0 := (Finset.inf'_le _ (Finset.mem_univ j)).trans_lt (sub_neg.mpr hz)
  let P := pathComponentIn U x
  have hConn : IsPathConnected (d '' P) := (isPathConnected_pathComponentIn h.source_mem).image hd
  obtain ⟨y, hy, hy₀⟩ := hConn.isConnected.isPreconnected.ordConnected.out
    (mem_image_of_mem d h) (mem_image_of_mem d (mem_pathComponentIn_self h.source_mem)) ⟨hdz.le, hdx⟩
  have hAll (k : ι) : s k ≤ dist y (c k) := sub_nonneg.mp (hy₀ ▸ Finset.inf'_le
    (fun l => dist y (c l) - s l) (Finset.mem_univ k))
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset ι).exists_mem_eq_inf' Finset.univ_nonempty
    (fun l => dist y (c l) - s l)
  exact ⟨y, hy, hAll, k, sub_eq_zero.mp (hk.symm.trans hy₀)⟩

set_option maxRecDepth 8500 in
set_option maxHeartbeats 8000000 in
/-- For a locally ball-mean field with an inverse-square tail, every
strict entrance reaches an enlarged shell at the same strict cutoff.
The branch where the field vanishes in the far exterior uses the
minimum principle within the reachable component. -/
theorem strict_component_reaches_contact_shell_of_ballMean_of_inverseSquare
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Spatial) (r s : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hrs : ∀ i, r i < s i) {f : Spatial → ℝ}
    (hf : ContinuousOn f (labelledBallExterior c r))
    (hMean : ∀ p ∈ labelledBallExterior c r, ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p)
    (hTail : ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ z : Spatial, B ≤ ‖z‖ → |f z| ≤ C / ‖z‖ ^ (2 : ℕ))
    (hDecay : ∀ ε > 0, ∃ L, ∀ z : Spatial, L ≤ ‖z‖ → |f z| < ε)
    {θ : ℝ} {x : Spatial} (hx : ∀ i, s i ≤ dist x (c i)) (hxθ : f x < θ) :
    ∃ y, JoinedIn (labelledBallExterior c r ∩ {z | f z < θ}) x y ∧
      (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
  classical
  let Ω := labelledBallExterior c r
  let U := Ω ∩ {z | f z < θ}
  let P := pathComponentIn U x
  have hxU : x ∈ U := ⟨fun i => (hrs i).trans_le (hx i), hxθ⟩
  have hU : IsOpen U := hf.isOpen_inter_preimage (isOpen_labelledBallExterior c r) isOpen_Iio
  have hPOpen : IsOpen P := hU.pathComponentIn x
  have hNegativeContact (z : Spatial) (hz : JoinedIn U x z) (hzNeg : f z < 0) :
      ∃ y, JoinedIn U x y ∧ (∀ i, s i ≤ dist y (c i)) ∧ ∃ i, dist y (c i) = s i := by
    by_cases hSep : ∀ i, s i ≤ dist z (c i)
    · let φ := (f z + min θ 0) / 2
      have hzMin := lt_min (show f z < θ from hz.target_mem.2) hzNeg
      have hzφ : f z < φ := by dsimp only [φ]; linarith
      have hφ : φ < min θ 0 := by dsimp only [φ]; linarith
      rcases strict_component_unbounded_or_contact_shell_of_ballMean c r s hrs hf hMean hSep hzφ with
        hFar | ⟨y, hy, hySep, hyContact⟩
      · obtain ⟨L, hL⟩ := hDecay (-φ) (neg_pos.mpr (hφ.trans_le (min_le_right _ _)))
        obtain ⟨y, hy, hyL⟩ := hFar L
        have hyCut : f y < φ := hy.target_mem.2
        have hyLower := (abs_lt.mp (hL y hyL)).1
        exfalso
        linarith only [hyCut, hyLower]
      · exact ⟨y, hz.trans (hy.mono (fun _ ht => ⟨ht.1, ht.2.trans (hφ.trans_le (min_le_left _ _))⟩)),
          hySep, hyContact⟩
    · push_neg at hSep
      obtain ⟨j, hj⟩ := hSep
      exact contact_shell_of_joinedIn_of_near c s hz hx hj
  by_cases hxNeg : f x < 0
  · exact hNegativeContact x (JoinedIn.refl hxU) hxNeg
  rcases strict_component_unbounded_or_contact_shell_of_ballMean c r s hrs hf hMean hx hxθ with hFar | hContact
  · have hθ : 0 < θ := (le_of_not_gt hxNeg).trans_lt hxθ
    obtain ⟨B, C, hB, hC, hTail⟩ := hTail
    obtain ⟨L, hL⟩ := hDecay θ hθ
    let D := ∑ i, (‖c i‖ + |s i|)
    let R := max (max B L) D
    have hR : 0 < R := hB.trans_le ((le_max_left _ _).trans (le_max_left _ _))
    have hFarExterior (z : Spatial) (hz : R < ‖z‖) : z ∈ U := by
      refine ⟨fun i => (hrs i).trans_le ?_, (le_abs_self _).trans_lt (hL z ?_)⟩
      · have hSum := Finset.single_le_sum (f := fun i => ‖c i‖ + |s i|)
          (fun i _ => add_nonneg (norm_nonneg (c i)) (abs_nonneg (s i))) (Finset.mem_univ i)
        change ‖c i‖ + |s i| ≤ D at hSum
        have hd : D ≤ ‖z‖ := (le_max_right _ _).trans hz.le
        have hTri := dist_triangle z (c i) 0
        rw [dist_zero_right, dist_zero_right] at hTri
        linarith only [hSum, hd, hTri, le_abs_self (s i)]
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans hz.le)
    obtain ⟨z, hz, hzR⟩ := hFar (R + 1)
    have hzFar : R < ‖z‖ := (lt_add_one R).trans_le hzR
    rcases negative_or_eqOn_zero_of_exterior_ballMean_of_inverseSquare hR.le hC
      (hf.mono (fun y hy => (hFarExterior y hy).1))
      (fun y hy => hMean y (hFarExterior y hy).1)
      (fun y hy => hTail y ((le_max_left _ _).trans ((le_max_left _ _).trans (show R < ‖y‖ from hy).le))) with
      ⟨w, hwR, hwNeg⟩ | hZero
    · have hMin : R < min ‖z‖ ‖w‖ := lt_min hzFar hwR
      have hZw := joinedIn_spatial_exterior (0 : Spatial) (hR.trans hMin) (x := z) (y := w)
        (by simpa only [dist_zero_right] using min_le_left ‖z‖ ‖w‖)
        (by simpa only [dist_zero_right] using min_le_right ‖z‖ ‖w‖)
      exact hNegativeContact w (hz.trans (hZw.mono fun y hy =>
        hFarExterior y (hMin.trans_le (by simpa only [dist_zero_right] using hy)))) hwNeg
    by_cases hNegP : ∃ y ∈ P, f y < 0
    · obtain ⟨y, hy, hNeg⟩ := hNegP
      exact hNegativeContact y hy hNeg
    have hNonneg : ∀ y ∈ P, 0 ≤ f y := fun y hy => le_of_not_gt (fun h => hNegP ⟨y, hy, h⟩)
    have hPΩ : P ⊆ Ω := fun _ hy => (pathComponentIn_subset hy).1
    have hPzero := eqOn_zero_of_nonneg_of_localBallMean hPOpen
      (isPathConnected_pathComponentIn hxU).isConnected.isPreconnected
      (hf.mono hPΩ) hNonneg (fun y hy => hMean y (hPΩ hy)) (show z ∈ P from hz) (hZero hzFar)
    have hOutside : ∃ p ∈ closure P, p ∉ Ω := by
      by_contra! hInside
      obtain ⟨K, hK, hEq⟩ := continuousOn_iff_isClosed.mp hf {0} isClosed_singleton
      have hPk : P ⊆ K := fun y hy => by
        have hMem : y ∈ f ⁻¹' {0} ∩ Ω := ⟨hPzero hy, hPΩ hy⟩
        rw [hEq] at hMem
        exact hMem.1
      have hCk := closure_minimal hPk hK
      have hCP : closure P ⊆ P := fun y hy => by
        have hMem : y ∈ f ⁻¹' {0} ∩ Ω := by rw [hEq]; exact ⟨hCk hy, hInside y hy⟩
        have hy₀ : f y = 0 := hMem.1
        exact mem_pathComponentIn_of_mem_closure_of_isOpen hU ⟨hMem.2, hy₀.trans_lt hθ⟩ hy
      have hAll : (univ : Set Spatial) ⊆ P := isPreconnected_univ.subset_of_closure_inter_subset hPOpen
        ⟨x, mem_univ _, mem_pathComponentIn_self hxU⟩ (fun _ hy => hCP hy.1)
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hCi := hPΩ (hAll (mem_univ (c i))) i
      rw [dist_self] at hCi
      exact (not_lt_of_ge (hr i)) hCi
    obtain ⟨p, hp, hpOutside⟩ := hOutside
    have hpNear : ∃ i, dist p (c i) ≤ r i := by
      by_contra! h
      exact hpOutside h
    obtain ⟨i, hi⟩ := hpNear
    obtain ⟨y, hyNear, hy⟩ := mem_closure_iff.mp hp {y | dist y (c i) < s i}
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const) (hi.trans_lt (hrs i))
    exact contact_shell_of_joinedIn_of_near c s hy hx hyNear
  · exact hContact

end Isomerization
