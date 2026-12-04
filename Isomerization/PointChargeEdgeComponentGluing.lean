import Isomerization.PointChargeAttractiveEdgeComponent
import Isomerization.PointChargeTwoApproachNegative

open Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

private theorem injective_pointCharge_update_near_partner
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → Spatial)
    (hx : Function.Injective x) (hSep : Pairwise fun a b => 1 ≤ dist (x a) (x b))
    (i j : ι) (y : Spatial) (hy : 0 < dist y (x j)) (hy' : dist y (x j) < 1) :
    Function.Injective (Function.update x i y) := by
  have hNe (a : ι) (_ : a ≠ i) : y ≠ x a := by
    intro heq
    by_cases haj : a = j
    · subst a
      rw [heq, dist_self] at hy
      exact (lt_irrefl 0 hy)
    · exact hy'.not_ge (heq ▸ hSep haj)
  exact (joinedIn_injective_spatial_layout_update x hx i y hNe).target_mem

/-- Disjoint attractive edges have the same negative component. The same
holds for shared-anchor edges when the anchor dominates the moving charge. -/
theorem pointChargeAttractiveEdgeComponent_eq_of_two_approaches
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) {i j k l : ι}
    (hki : k ≠ i) (hji : j ≠ i) (hjk : j ≠ k) (hli : l ≠ i) (hlk : l ≠ k)
    (hQ₁ : q i * q j < 0) (hQ₂ : q k * q l < 0) (hUpper : j = l → |q k| ≤ |q j|) :
    pointChargeAttractiveEdgeComponent q i j = pointChargeAttractiveEdgeComponent q k l := by
  obtain ⟨x, hSep⟩ := exists_pairwise_separated_labelled_centres (ι := ι) 1
  have hx : Function.Injective x := by
    intro a b heq
    by_contra! hab
    have hD : 1 ≤ dist (x a) (x b) := hSep hab
    rw [heq, dist_self] at hD
    norm_num at hD
  obtain ⟨h, hh, hNeg⟩ :=
    exists_pointChargeTwoApproaches_rect_negative q x hx hki hji hjk hli hlk hQ₁ hQ₂ hUpper
  let H := min h (1 / 2)
  have hH : 0 < H := lt_min hh (by norm_num)
  have hHh : H ≤ h := min_le_left _ _
  have hH₁ : H < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let d := SpatialSO3.thirdAxis.val
  have hd : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property
  have hDistAdd (a : Spatial) (p : ℝ) (hp : 0 ≤ p) : dist (a + p • d) a = p := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_of_nonneg hp]
  have hDistSub (a : Spatial) (p : ℝ) (hp : 0 ≤ p) : dist (a - p • d) a = p := by
    rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul, hd,
      mul_one, Real.norm_of_nonneg hp]
  let X := Function.update x k (x l - H • d)
  let Y := Function.update x i (x j + H • d)
  have hX : Function.Injective X := injective_pointCharge_update_near_partner x hx hSep k l _
    (by rw [hDistSub _ _ hH.le]; exact hH) (by rw [hDistSub _ _ hH.le]; exact hH₁)
  have hY : Function.Injective Y := injective_pointCharge_update_near_partner x hx hSep i j _
    (by rw [hDistAdd _ _ hH.le]; exact hH) (by rw [hDistAdd _ _ hH.le]; exact hH₁)
  obtain ⟨R, hR, hRSub⟩ := exists_pointCharge_pair_puncturedBall_negative q X hX hQ₁
  obtain ⟨S, hS, hSSub⟩ := exists_pointCharge_pair_puncturedBall_negative q Y hY hQ₂
  let r := min H R / 2
  let s := min H S / 2
  have hr : 0 < r := half_pos (lt_min hH hR)
  have hs : 0 < s := half_pos (lt_min hH hS)
  have hrH : r ≤ H := (half_lt_self (lt_min hH hR)).le.trans (min_le_left _ _)
  have hsH : s ≤ H := (half_lt_self (lt_min hH hS)).le.trans (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hH hR)).trans_le (min_le_right _ _)
  have hsS : s < S := (half_lt_self (lt_min hH hS)).trans_le (min_le_right _ _)
  let u := pointChargeTwoApproaches x i j k l r H
  let v := pointChargeTwoApproaches x i j k l H s
  have hu : u ∈ pointChargePairCollar X i j R := by
    refine ⟨x j + r • d, ?_, rfl⟩
    change 0 < dist (x j + r • d) (X j) ∧ dist (x j + r • d) (X j) < R
    have hxj : X j = x j := Function.update_of_ne hjk _ _
    rw [hxj, hDistAdd _ _ hr.le]
    exact ⟨hr, hrR⟩
  have hv : v ∈ pointChargePairCollar Y k l S := by
    refine ⟨x l - s • d, ?_, ?_⟩
    · change 0 < dist (x l - s • d) (Y l) ∧ dist (x l - s • d) (Y l) < S
      have hxl : Y l = x l := Function.update_of_ne hli _ _
      rw [hxl, hDistSub _ _ hs.le]
      exact ⟨hs, hsS⟩
    · exact Function.update_comm hki.symm (x j + H • d) (x l - s • d) x
  have hCollarR : pointChargePairCollar X i j R ⊆ negativePointChargeSector q := by
    rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    exact hRSub p hp₁ hp₂
  have hCollarS : pointChargePairCollar Y k l S ⊆ negativePointChargeSector q := by
    rintro _ ⟨p, ⟨hp₁, hp₂⟩, rfl⟩
    exact hSSub p hp₁ hp₂
  have hu' := pointChargeAttractiveEdgeComponent_of_mem_collar hX hR hCollarR hu
  have hv' := pointChargeAttractiveEdgeComponent_of_mem_collar hY hS hCollarS hv
  let P := Ioc (0 : ℝ) H ×ˢ Ioc (0 : ℝ) H
  have hStart : (r, H) ∈ P := ⟨⟨hr, hrH⟩, ⟨hH, le_rfl⟩⟩
  have hEnd : (H, s) ∈ P := ⟨⟨hH, le_rfl⟩, ⟨hs, hsH⟩⟩
  have hConv : Convex ℝ P := (convex_Ioc (𝕜 := ℝ) 0 H).prod (convex_Ioc (𝕜 := ℝ) 0 H)
  have hP := (hConv.isPathConnected ⟨_, hStart⟩).joinedIn _ hStart _ hEnd
  have hSub : (fun rs : ℝ × ℝ => pointChargeTwoApproaches x i j k l rs.1 rs.2) ''
      P ⊆ negativePointChargeSector q := by
    rintro _ ⟨⟨a,b⟩, ⟨⟨ha, haH⟩, ⟨hb, hbH⟩⟩, rfl⟩
    exact hNeg a b ha (haH.trans hHh) hb (hbH.trans hHh)
  have huv : JoinedIn (negativePointChargeSector q) u v :=
    (hP.map_continuousOn (continuous_pointChargeTwoApproaches x i j k l).continuousOn).mono hSub
  exact pointChargeAttractiveEdgeComponent_eq_of_inter_nonempty hQ₁ hQ₂
    ⟨u, hu', pointChargeAttractiveEdgeComponent_of_joinedIn huv hv'⟩

end Isomerization
