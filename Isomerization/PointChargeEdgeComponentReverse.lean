import Isomerization.PointChargeAttractiveEdgeComponent

open Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The collision component does not depend on which endpoint of its
attractive edge was designated as moving. -/
theorem pointChargeAttractiveEdgeComponent_eq_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) {i j : ι} (hq : q i * q j < 0) :
    pointChargeAttractiveEdgeComponent q i j = pointChargeAttractiveEdgeComponent q j i := by
  have hq' : q j * q i < 0 := by simpa only [mul_comm] using hq
  apply pointChargeAttractiveEdgeComponent_eq_of_inter_nonempty hq hq'
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hq
  obtain ⟨x, hx⟩ := exists_pairwise_separated_labelled_centres (ι := ι) 1
  have hInj : Function.Injective x := by
    intro a b h
    by_contra! hne
    have hd : 1 ≤ dist (x a) (x b) := hx hne
    rw [h, dist_self] at hd
    norm_num at hd
  let R := pointChargePairRadius q i j 1
  let T := pointChargePairRadius q j i (1 / 2)
  have hR : 0 < R := pointChargePairRadius_pos q (by norm_num) hq
  have hT : 0 < T := pointChargePairRadius_pos q (by norm_num) hq'
  let r := min R T / 2
  have hr : 0 < r := half_pos (lt_min hR hT)
  have hrR : r < R := (half_lt_self (lt_min hR hT)).trans_le (min_le_left _ _)
  have hrT : r < T := (half_lt_self (lt_min hR hT)).trans_le (min_le_right _ _)
  have hrB : r < 1 / 2 := hrR.trans_le (min_le_left _ _)
  let v := x j + r • SpatialSO3.thirdAxis.val
  let z := Function.update x i v
  have hd : dist v (x j) = r := by
    have hAxis : ‖SpatialSO3.thirdAxis.val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property
    dsimp [v]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one,
      Real.norm_of_nonneg hr.le]
  have hSub : pointChargePairCollar x i j R ⊆ negativePointChargeSector q := by
    rintro _ ⟨y, ⟨hy, hyR⟩, rfl⟩
    exact pointChargeSector_update_mem_of_pair_separated_others q x hq (by norm_num)
      (fun _ _ _ _ hab => hx hab) hy hyR
  have hz : z ∈ pointChargePairCollar x i j R := ⟨v, ⟨hd ▸ hr, hd ▸ hrR⟩, rfl⟩
  have hzInj : Function.Injective z := (hSub hz).1
  have hzDist (a : ι) (hai : a ≠ i) (haj : a ≠ j) : 1 / 2 ≤ dist (z i) (z a) := by
    have hTriangle := dist_triangle (x j) v (x a)
    rw [dist_comm (x j) v, hd] at hTriangle
    have hOld := hx haj.symm
    simp only [z, Function.update_self, Function.update_of_ne hai]
    linarith only [hTriangle, hOld, hrB]
  have hzSep (a b : ι) (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
      1 / 2 ≤ dist (z a) (z b) := by
    by_cases hai : a = i
    · subst a
      exact hzDist b hab.symm hb
    by_cases hbi : b = i
    · subst b
      rw [dist_comm]
      exact hzDist a hai ha
    simp only [z, Function.update_of_ne hai, Function.update_of_ne hbi]
    exact (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (hx hab)
  have hSub' : pointChargePairCollar z j i T ⊆ negativePointChargeSector q := by
    rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact pointChargeSector_update_mem_of_pair_separated_others q z hq' (by norm_num)
      hzSep hy hyT
  have hz' : z ∈ pointChargePairCollar z j i T := by
    have hzD : dist (z j) (z i) = r := by
      simpa only [z, Function.update_self, Function.update_of_ne hij.symm, dist_comm (x j) v] using hd
    exact ⟨z j, ⟨hzD ▸ hr, hzD ▸ hrT⟩, Function.update_eq_self_iff.mpr rfl⟩
  exact ⟨z, pointChargeAttractiveEdgeComponent_of_mem_collar hInj hR hSub hz,
    pointChargeAttractiveEdgeComponent_of_mem_collar hzInj hT hSub' hz'⟩

end Isomerization
