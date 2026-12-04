import Isomerization.MultiClusterFixedShapeBinding
import Mathlib.Analysis.NormedSpace.Connected

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

theorem continuous_update_spatial_layout {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i : ι) : Continuous (Function.update x i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using (continuous_id : Continuous (fun y : Spatial => y))
  · simpa only [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : Spatial => x j))

/-- A single label in physical space can move to any unoccupied position
while all other labels stay fixed. -/
theorem joinedIn_injective_spatial_layout_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → Spatial) (hx : Function.Injective x) (i : ι) (y : Spatial)
    (hy : ∀ j, j ≠ i → y ≠ x j) :
    JoinedIn {w : ι → Spatial | Function.Injective w} x (Function.update x i y) := by
  let C := x '' ({i}ᶜ : Set ι)
  have hFinite : C.Finite := (finite_univ.subset (subset_univ _)).image x
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by rw [finrank_euclideanSpace_fin]; decide)
  have hxi : x i ∈ Cᶜ := by
    rintro ⟨j, hj, heq⟩
    exact hj (Set.mem_singleton_iff.mpr (hx heq))
  have hyi : y ∈ Cᶜ := by
    rintro ⟨j, hj, heq⟩
    exact hy j (fun h => hj (Set.mem_singleton_iff.mpr h)) heq.symm
  have hPath := (hFinite.countable.isPathConnected_compl_of_one_lt_rank hRank).joinedIn (x i) hxi y hyi
  have hMap := hPath.map_continuousOn (continuous_update_spatial_layout x i).continuousOn
  have hImage : (Function.update x i) '' Cᶜ ⊆ {w : ι → Spatial | Function.Injective w} := by
    rintro _ ⟨z, hz, rfl⟩ p q heq
    have hz' (j : ι) (hj : j ≠ i) : z ≠ x j := by
      intro h
      exact hz ⟨j, hj, h.symm⟩
    by_cases hp : p = i
    · subst p
      by_cases hq : q = i
      · exact hq.symm
      exact (hz' q hq (by simpa only [Function.update_self, Function.update_of_ne hq] using heq)).elim
    by_cases hq : q = i
    · subst q
      exact (hz' p hp (by simpa only [Function.update_self, Function.update_of_ne hp] using heq.symm)).elim
    · exact hx (by simpa only [Function.update_of_ne hp, Function.update_of_ne hq] using heq)
  have hxself : Function.update x i (x i) = x := Function.update_eq_self_iff.mpr rfl
  simpa only [hxself] using hMap.mono hImage

private theorem joinedIn_injective_spatial_layouts_of_disjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → Spatial)
    (hx : Function.Injective x) (hy : Function.Injective y) (hDisj : ∀ i j, y i ≠ x j) :
    JoinedIn {w : ι → Spatial | Function.Injective w} x y := by
  let m (s : Finset ι) (j : ι) := if j ∈ s then y j else x j
  have hInj (s : Finset ι) : Function.Injective (m s) := by
    intro a b heq
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · exact hy (by simpa only [m, if_pos ha, if_pos hb] using heq)
      · exact (hDisj a b (by simpa only [m, if_pos ha, if_neg hb] using heq)).elim
    · by_cases hb : b ∈ s
      · exact (hDisj b a (by simpa only [m, if_pos hb, if_neg ha] using heq.symm)).elim
      · exact hx (by simpa only [m, if_neg ha, if_neg hb] using heq)
  have h (s : Finset ι) : JoinedIn {w : ι → Spatial | Function.Injective w} x (m s) := by
    induction s using Finset.induction_on with
    | empty =>
      have hRefl : JoinedIn {w : ι → Spatial | Function.Injective w} x x := JoinedIn.refl hx
      simpa only [m, Finset.notMem_empty, if_false] using hRefl
    | @insert i s hi ih =>
      have hVacant (j : ι) (hj : j ≠ i) : y i ≠ m s j := by
        by_cases hjs : j ∈ s
        · exact fun h => hj ((hy (by simpa only [m, if_pos hjs] using h)).symm)
        · simpa only [m, if_neg hjs] using hDisj i j
      have hMove := joinedIn_injective_spatial_layout_update (m s) (hInj s) i (y i) hVacant
      have hUpdate : Function.update (m s) i (y i) = m (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [m]
        · simp [m, Finset.mem_insert, hj]
      rw [hUpdate] at hMove
      exact ih.trans hMove
  simpa only [m, Finset.mem_univ, if_true] using h Finset.univ

/-- Ordered collision-free configurations in three-dimensional space
can be joined by paths that preserve every label. -/
theorem joinedIn_injective_spatial_layouts {ι : Type*} [Fintype ι]
    (x y : ι → Spatial) (hx : Function.Injective x) (hy : Function.Injective y) :
    JoinedIn {w : ι → Spatial | Function.Injective w} x y := by
  classical
  obtain ⟨c, hc⟩ := exists_pairwise_separated_labelled_centres (ι := ι) 1
  have hC : Function.Injective c := by
    intro i j heq
    by_contra h
    have h' : 1 ≤ dist (c i) (c j) := hc h
    rw [heq, dist_self] at h'
    norm_num at h'
  let R := (∑ i, ‖x i‖) + (∑ i, ‖y i‖) + (∑ i, ‖c i‖) + 1
  let v := R • SpatialSO3.thirdAxis.val
  have hR : 0 < R := by dsimp only [R]; positivity
  have hv : ‖v‖ = R := by
    have hAxis : ‖SpatialSO3.thirdAxis.val‖ = 1 := mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property
    rw [show ‖v‖ = ‖R • SpatialSO3.thirdAxis.val‖ from rfl, norm_smul, hAxis, mul_one,
      Real.norm_of_nonneg hR.le]
  let z (i : ι) := v + c i
  have hz : Function.Injective z := fun _ _ h => hC (add_left_cancel h)
  have hX (i j : ι) : z i ≠ x j := by
    intro heq
    have hShift : v = x j - c i := by rw [← heq]; dsimp only [z]; abel
    have h := norm_sub_le (x j) (c i)
    rw [← hShift, hv] at h
    dsimp only [R] at h
    have hXj := Finset.single_le_sum (f := fun j => ‖x j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have hCi := Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hY : 0 ≤ ∑ i, ‖y i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h, hXj, hCi, hY]
  have hY (i j : ι) : z i ≠ y j := by
    intro heq
    have hShift : v = y j - c i := by rw [← heq]; dsimp only [z]; abel
    have h := norm_sub_le (y j) (c i)
    rw [← hShift, hv] at h
    dsimp only [R] at h
    have hYj := Finset.single_le_sum (f := fun j => ‖y j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have hCi := Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have hX : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith only [h, hYj, hCi, hX]
  exact (joinedIn_injective_spatial_layouts_of_disjoint x z hx hz hX).trans
    (joinedIn_injective_spatial_layouts_of_disjoint y z hy hz hY).symm

end Isomerization
