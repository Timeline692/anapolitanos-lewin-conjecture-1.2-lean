import Isomerization.PointChargePairCollarTransport

open Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The original centre of each label during two independent approaches. -/
def pointChargeApproachAnchor {ι : Type*} [DecidableEq ι] (i j k l a : ι) : ι :=
  if a = i then j else if a = k then l else a

/-- Two approaching labels move in opposite directions from their respective
fixed partners. The partners may be the same label. -/
def pointChargeTwoApproaches {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j k l : ι) (r s : ℝ) : ι → Spatial :=
  Function.update
    (Function.update x k (x l - s • SpatialSO3.thirdAxis.val))
    i (x j + r • SpatialSO3.thirdAxis.val)

theorem continuous_pointChargeTwoApproaches {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j k l : ι) :
    Continuous (fun rs : ℝ × ℝ => pointChargeTwoApproaches x i j k l rs.1 rs.2) := by
  apply continuous_pi
  intro a
  by_cases hi : a = i
  · subst a
    simp only [pointChargeTwoApproaches, Function.update_self]
    exact continuous_const.add (continuous_fst.smul continuous_const)
  by_cases hk : a = k
  · subst a
    simp only [pointChargeTwoApproaches, Function.update_of_ne hi, Function.update_self]
    exact continuous_const.sub (continuous_snd.smul continuous_const)
  simp only [pointChargeTwoApproaches, Function.update_of_ne hi, Function.update_of_ne hk]
  exact continuous_const

/-- Classify the only pairs whose anchor centres coincide. -/
theorem pointChargeApproachAnchor_eq_of_ne {ι : Type*} [DecidableEq ι]
    {i j k l a b : ι} (hik : i ≠ k) (hab : a ≠ b)
    (h : pointChargeApproachAnchor i j k l a = pointChargeApproachAnchor i j k l b) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) ∨ (a = k ∧ b = l) ∨ (a = l ∧ b = k) ∨
      (j = l ∧ ((a = i ∧ b = k) ∨ (a = k ∧ b = i))) := by
  by_cases hai : a = i
  · subst a
    by_cases hbk : b = k
    · subst b
      have hjl : j = l := by simpa [pointChargeApproachAnchor, hik.symm] using h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hjl, Or.inl ⟨rfl, rfl⟩⟩)))
    · have hjb : j = b := by simpa [pointChargeApproachAnchor, hab.symm, hbk] using h
      exact Or.inl ⟨rfl, hjb.symm⟩
  by_cases hak : a = k
  · subst a
    by_cases hbi : b = i
    · subst b
      have hlj : l = j := by simpa [pointChargeApproachAnchor, hik.symm] using h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hlj.symm, Or.inr ⟨rfl, rfl⟩⟩)))
    · have hlb : l = b := by simpa [pointChargeApproachAnchor, hai, hbi, hab.symm] using h
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hlb.symm⟩))
  by_cases hbi : b = i
  · subst b
    have haj : a = j := by simpa [pointChargeApproachAnchor, hai, hak] using h
    exact Or.inr (Or.inl ⟨haj, rfl⟩)
  by_cases hbk : b = k
  · subst b
    have hal : a = l := by simpa [pointChargeApproachAnchor, hai, hak, hbi] using h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hal, rfl⟩)))
  exact (hab (by simpa [pointChargeApproachAnchor, hai, hak, hbi, hbk] using h)).elim

private theorem norm_pointChargeAxis : ‖SpatialSO3.thirdAxis.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property

theorem dist_pointChargeTwoApproaches_anchor_le {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j k l : ι) {r s h : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrh : r ≤ h) (hsh : s ≤ h) (a : ι) :
    dist (pointChargeTwoApproaches x i j k l r s a) (x (pointChargeApproachAnchor i j k l a)) ≤ h := by
  by_cases hai : a = i
  · subst a
    simp only [pointChargeTwoApproaches, pointChargeApproachAnchor, Function.update_self, ite_true]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pointChargeAxis, mul_one,
      Real.norm_of_nonneg hr]
    exact hrh
  by_cases hak : a = k
  · subst a
    simp only [pointChargeTwoApproaches, pointChargeApproachAnchor, Function.update_of_ne hai,
      Function.update_self, if_neg hai, ite_true]
    rw [dist_eq_norm, sub_right_comm,
      sub_self, zero_sub, norm_neg, norm_smul, norm_pointChargeAxis, mul_one, Real.norm_of_nonneg hs]
    exact hsh
  simp only [pointChargeTwoApproaches, pointChargeApproachAnchor, Function.update_of_ne hai,
    Function.update_of_ne hak, if_neg hai, if_neg hak, dist_self]
  exact hr.trans hrh

/-- Separation is retained between distinct anchor centres. -/
theorem dist_pointChargeTwoApproaches_ge_of_anchor_ne {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j k l : ι) {r s h δ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrh : r ≤ h) (hsh : s ≤ h) (hx : Pairwise fun a b => δ ≤ dist (x a) (x b))
    {a b : ι} (hab : pointChargeApproachAnchor i j k l a ≠ pointChargeApproachAnchor i j k l b) :
    δ - 2 * h ≤
      dist (pointChargeTwoApproaches x i j k l r s a) (pointChargeTwoApproaches x i j k l r s b) := by
  let y := pointChargeTwoApproaches x i j k l r s
  let u := x (pointChargeApproachAnchor i j k l a)
  let v := x (pointChargeApproachAnchor i j k l b)
  have ha : dist (y a) u ≤ h := dist_pointChargeTwoApproaches_anchor_le x i j k l hr hs hrh hsh a
  have hb : dist (y b) v ≤ h := dist_pointChargeTwoApproaches_anchor_le x i j k l hr hs hrh hsh b
  have hLow : δ ≤ dist u v := hx hab
  have hTri := dist_triangle u (y a) v
  have hTri' := dist_triangle (y a) (y b) v
  rw [dist_comm u (y a)] at hTri
  linarith only [ha, hb, hLow, hTri, hTri']

theorem dist_pointChargeTwoApproaches_left {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) {i j k l : ι} (hji : j ≠ i) (hjk : j ≠ k)
    {r s : ℝ} (hr : 0 ≤ r) :
    let y := pointChargeTwoApproaches x i j k l r s
    dist (y i) (y j) = r := by
  simp only [pointChargeTwoApproaches, Function.update_self, Function.update_of_ne hji,
    Function.update_of_ne hjk]
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_pointChargeAxis, mul_one,
    Real.norm_of_nonneg hr]

theorem dist_pointChargeTwoApproaches_right {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) {i j k l : ι} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k)
    {r s : ℝ} (hs : 0 ≤ s) :
    let y := pointChargeTwoApproaches x i j k l r s
    dist (y k) (y l) = s := by
  simp only [pointChargeTwoApproaches, Function.update_self, Function.update_of_ne hki,
    Function.update_of_ne hli, Function.update_of_ne hlk]
  rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
    norm_pointChargeAxis, mul_one, Real.norm_of_nonneg hs]

theorem dist_pointChargeTwoApproaches_satellites_of_same_anchor {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) {i j k : ι} (hki : k ≠ i) {r s : ℝ} (hrs : 0 ≤ r + s) :
    let y := pointChargeTwoApproaches x i j k j r s
    dist (y i) (y k) = r + s := by
  simp only [pointChargeTwoApproaches, Function.update_self, Function.update_of_ne hki]
  have hEq : (x j + r • SpatialSO3.thirdAxis.val) - (x j - s • SpatialSO3.thirdAxis.val) =
      (r + s) • SpatialSO3.thirdAxis.val := by module
  rw [dist_eq_norm, hEq, norm_smul, norm_pointChargeAxis, mul_one, Real.norm_of_nonneg hrs]

theorem injective_pointChargeTwoApproaches {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) {i j k l : ι} (hki : k ≠ i)
    (hji : j ≠ i) (hjk : j ≠ k) (hli : l ≠ i) (hlk : l ≠ k)
    {r s h δ : ℝ} (hr : 0 < r) (hs : 0 < s) (hrh : r ≤ h) (hsh : s ≤ h)
    (hδ : 0 < δ - 2 * h) (hx : Pairwise fun a b => δ ≤ dist (x a) (x b)) :
    Function.Injective (pointChargeTwoApproaches x i j k l r s) := by
  let y := pointChargeTwoApproaches x i j k l r s
  have hLeft : dist (y i) (y j) = r :=
    dist_pointChargeTwoApproaches_left x hji hjk hr.le
  have hRight : dist (y k) (y l) = s :=
    dist_pointChargeTwoApproaches_right x hki hli hlk hs.le
  intro a b hab
  by_contra! hne
  have hd : dist (y a) (y b) = 0 := dist_eq_zero.mpr hab
  by_cases hA : pointChargeApproachAnchor i j k l a = pointChargeApproachAnchor i j k l b
  · rcases pointChargeApproachAnchor_eq_of_ne hki.symm hne hA with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hjl, H⟩
    · exact hr.ne' (hLeft.symm.trans hd)
    · rw [dist_comm] at hd
      exact hr.ne' (hLeft.symm.trans hd)
    · exact hs.ne' (hRight.symm.trans hd)
    · rw [dist_comm] at hd
      exact hs.ne' (hRight.symm.trans hd)
    · subst l
      have hSat : dist (y i) (y k) = r + s :=
        dist_pointChargeTwoApproaches_satellites_of_same_anchor x hki (add_nonneg hr.le hs.le)
      rcases H with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (add_pos hr hs).ne' (hSat.symm.trans hd)
      · rw [dist_comm] at hd
        exact (add_pos hr hs).ne' (hSat.symm.trans hd)
  · have hGe := dist_pointChargeTwoApproaches_ge_of_anchor_ne x i j k l hr.le hs.le hrh hsh hx hA
    exact (hδ.trans_le hGe).ne' hd

end Isomerization
