import Isomerization.MultiClusterFixedShapeBinding

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The Coulomb sum over unordered pairs, written as half the ordered sum.
The diagonal terms are zero in the ambient extension. -/
def pointChargeEnergy {ι : Type*} [Fintype ι] (q : ι → ℝ) (x : ι → Spatial) : ℝ :=
  (∑ p : ι × ι, q p.1 * q p.2 / dist (x p.1) (x p.2)) / 2

/-- Labelled configurations with no collisions and strictly negative
electrostatic energy. -/
def negativePointChargeSector {ι : Type*} [Fintype ι] (q : ι → ℝ) : Set (ι → Spatial) :=
  {x | Function.Injective x ∧ pointChargeEnergy q x < 0}

theorem exists_attractive_partner_of_sum_zero {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hSum : ∑ i, q i = 0) (i : ι) (hi : q i ≠ 0) :
    ∃ j, q i * q j < 0 := by
  classical
  by_contra! h
  have hTot : ∑ j, q i * q j = 0 := by rw [← Finset.mul_sum, hSum, mul_zero]
  have hSelf : q i * q i ≤ ∑ j, q i * q j :=
    Finset.single_le_sum (f := fun j => q i * q j) (fun j _ => h j) (Finset.mem_univ i)
  rw [hTot] at hSelf
  exact (mul_self_pos.mpr hi).not_ge hSelf

private theorem exists_ne_zero_charge {ι : Type*} {q : ι → ℝ} (hq : q ≠ 0) : ∃ i, q i ≠ 0 := by
  by_contra! h
  exact hq (funext h)

theorem exists_attractive_pair_of_neutral_nonzero {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (hSum : ∑ i, q i = 0) (hq : q ≠ 0) : ∃ i j, q i * q j < 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_charge hq
  obtain ⟨j, hj⟩ := exists_attractive_partner_of_sum_zero q hSum i hi
  exact ⟨i, j, hj⟩

private theorem mul_neg_of_same_sign_left {a b c : ℝ}
    (hab : 0 < a * b) (hac : a * c < 0) : b * c < 0 := by
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases mul_neg_iff.mp hac with ⟨_, hc⟩ | ⟨ha', _⟩
    · exact mul_neg_of_pos_of_neg hb hc
    · exact (ha.not_gt ha').elim
  · rcases mul_neg_iff.mp hac with ⟨ha', _⟩ | ⟨_, hc⟩
    · exact (ha'.not_gt ha).elim
    · exact mul_neg_of_neg_of_pos hb hc

/-- Two nonzero neutral lists have a common attractive pair, or one
list has an attractive pair incident to a zero-charge label of the other. -/
theorem common_attractive_pair_or_zero_charge_endpoint
    {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hQ : ∑ i, q i = 0) (hP : ∑ i, p i = 0) (hq : q ≠ 0) :
    (∃ i j, q i * q j < 0 ∧ p i * p j < 0) ∨
    (∃ i j, q i * q j < 0 ∧ p i = 0) ∨
    (∃ i j, p i * p j < 0 ∧ q i = 0) := by
  classical
  by_cases hShared : ∃ i j, q i * q j < 0 ∧ p i * p j < 0
  · exact Or.inl hShared
  by_cases hQleave : ∃ i j, q i * q j < 0 ∧ p i = 0
  · exact Or.inr (Or.inl hQleave)
  by_cases hPleave : ∃ i j, p i * p j < 0 ∧ q i = 0
  · exact Or.inr (Or.inr hPleave)
  exfalso
  have hQP (i : ι) (hi : q i ≠ 0) : p i ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := exists_attractive_partner_of_sum_zero q hQ i hi
    exact hQleave ⟨i, j, hj, h⟩
  have hPQ (i : ι) (hi : p i ≠ 0) : q i ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := exists_attractive_partner_of_sum_zero p hP i hi
    exact hPleave ⟨i, j, hj, h⟩
  obtain ⟨i, hi⟩ := exists_ne_zero_charge hq
  obtain ⟨j, hij⟩ := exists_attractive_partner_of_sum_zero q hQ i hi
  obtain ⟨k, hik⟩ := exists_attractive_partner_of_sum_zero p hP i (hQP i hi)
  have hJ : q j ≠ 0 := (mul_ne_zero_iff.mp hij.ne).2
  have hK : p k ≠ 0 := (mul_ne_zero_iff.mp hik.ne).2
  have hSameQ : 0 < q i * q k :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hShared ⟨i, k, h, hik⟩)) (mul_ne_zero hi (hPQ k hK)).symm
  have hSameP : 0 < p i * p j :=
    lt_of_le_of_ne (le_of_not_gt (fun h => hShared ⟨i, j, hij, h⟩))
      (mul_ne_zero (hQP i hi) (hQP j hJ)).symm
  exact hShared ⟨k, j, mul_neg_of_same_sign_left hSameQ hij,
    mul_comm (p j) (p k) ▸ mul_neg_of_same_sign_left hSameP hik⟩

private theorem exists_pos_lower_pairwise_dist {ι : Type*} [Fintype ι]
    (x : ι → Spatial) (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, a ≠ b → δ ≤ dist (x a) (x b) := by
  classical
  let F := (Finset.univ : Finset ι).offDiag
  obtain ⟨p, hp, hMin⟩ := Finset.exists_min_image F (fun p => dist (x p.1) (x p.2))
    ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩
  refine ⟨dist (x p.1) (x p.2), dist_pos.mpr (fun h => (Finset.mem_offDiag.mp hp).2.2 (hx h)), ?_⟩
  intro a b hab
  exact hMin (a, b) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩)

/-- Isolate one unordered Coulomb term and bound all other terms
using a lower distance for all other distinct pairs. -/
theorem pointChargeEnergy_le_pair_add_bound {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) {i j : ι} (hij : i ≠ j) {δ : ℝ} (hδ : 0 < δ)
    (hSep : ∀ p r, p ≠ r → (p, r) ≠ (i, j) → (p, r) ≠ (j, i) → δ ≤ dist (x p) (x r)) :
    pointChargeEnergy q x ≤ q i * q j / dist (x i) (x j) +
      (∑ p : ι × ι, |q p.1 * q p.2| / δ) / 2 := by
  classical
  let E (p : ι × ι) := q p.1 * q p.2 / dist (x p.1) (x p.2)
  let I := (Finset.univ : Finset (ι × ι)).erase (i, j)
  let J := I.erase (j, i)
  have hji : (j, i) ∈ I := Finset.mem_erase.mpr
    ⟨fun h => hij (congrArg Prod.snd h), Finset.mem_univ _⟩
  have hSplit : (∑ p, E p) = (∑ p ∈ J, E p) + E (j, i) + E (i, j) := by
    rw [Finset.sum_erase_add _ _ hji, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have hSym : E (j, i) = E (i, j) := by
    change q j * q i / dist (x j) (x i) = q i * q j / dist (x i) (x j)
    rw [mul_comm, dist_comm]
  have hRem : (∑ p ∈ J, E p) ≤ ∑ p : ι × ι, |q p.1 * q p.2| / δ := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      (fun _ _ _ => div_nonneg (abs_nonneg _) hδ.le))
    apply Finset.sum_le_sum
    rintro ⟨p, r⟩ hp
    by_cases hpr : p = r
    · subst r
      simp only [E, dist_self, div_zero]
      positivity
    have hp₁ := Finset.ne_of_mem_erase (Finset.mem_erase.mp hp).2
    have hp₂ := Finset.ne_of_mem_erase hp
    have hpd := hSep p r hpr hp₁ hp₂
    refine (le_abs_self _).trans ?_
    rw [show E (p, r) = q p * q r / dist (x p) (x r) from rfl, abs_div, abs_of_nonneg dist_nonneg]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hδ hpd
  change (∑ p, E p) / 2 ≤ E (i, j) + _
  rw [hSplit, hSym]
  linarith only [hRem]

/-- A radius for an attractive pair when the other labels have the
indicated lower separation. -/
def pointChargePairRadius {ι : Type*} [Fintype ι] (q : ι → ℝ) (i j : ι) (δ : ℝ) : ℝ :=
  min (δ / 2) (-(q i * q j) / ((∑ p : ι × ι, |q p.1 * q p.2| / (δ / 2)) + 1))

theorem pointChargePairRadius_pos {ι : Type*} [Fintype ι] (q : ι → ℝ) {i j : ι} {δ : ℝ}
    (hδ : 0 < δ) (hAttr : q i * q j < 0) :
    0 < pointChargePairRadius q i j δ := by
  unfold pointChargePairRadius
  exact lt_min (by positivity) (div_pos (neg_pos.mpr hAttr) (by positivity))

/-- A uniform separation of the unaffected labels supplies a uniform
negative collision collar for a fixed attractive pair. -/
theorem pointChargeSector_update_mem_of_pair_separated_others
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) {i j : ι} (hAttr : q i * q j < 0)
    {δ : ℝ} (hδ : 0 < δ) (hSep : ∀ a b, a ≠ i → b ≠ i → a ≠ b → δ ≤ dist (x a) (x b))
    {y : Spatial} (hy : 0 < dist y (x j)) (hyR : dist y (x j) < pointChargePairRadius q i j δ) :
    Function.update x i y ∈ negativePointChargeSector q := by
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hAttr
  let C := ∑ p : ι × ι, |q p.1 * q p.2| / (δ / 2)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  change dist y (x j) < min (δ / 2) (-(q i * q j) / (C + 1)) at hyR
  let v := Function.update x i y
  have hyδ : dist y (x j) < δ / 2 := hyR.trans_le (min_le_left _ _)
  have hOuter (r : ι) (hr : r ≠ j) (hri : r ≠ i) : δ / 2 ≤ dist y (x r) := by
    have h := dist_triangle (x j) y (x r)
    rw [dist_comm (x j) y] at h
    linarith only [hSep j r hij.symm hri hr.symm, hyδ, h]
  have hVsep (p r : ι) (hpr : p ≠ r) (h₁ : (p, r) ≠ (i, j)) (h₂ : (p, r) ≠ (j, i)) :
      δ / 2 ≤ dist (v p) (v r) := by
    by_cases hp : p = i
    · subst p
      have hrj : r ≠ j := fun h => h₁ (by subst r; rfl)
      simpa only [v, Function.update_self, Function.update_of_ne hpr.symm] using hOuter r hrj hpr.symm
    by_cases hr : r = i
    · subst r
      have hpj : p ≠ j := fun h => h₂ (by subst p; rfl)
      simpa only [v, Function.update_self, Function.update_of_ne hp, dist_comm (x p) y] using hOuter p hpj hp
    · have h := hSep p r hp hr hpr
      simp only [v, Function.update_of_ne hp, Function.update_of_ne hr]
      linarith only [h, hδ]
  have hvij : dist (v i) (v j) = dist y (x j) := by
    simp only [v, Function.update_self, Function.update_of_ne hij.symm]
  have hvInj : Function.Injective v := by
    intro p r heq
    by_contra hne
    by_cases h₁ : (p, r) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      exact hy.ne' (by rw [← hvij, heq, dist_self])
    by_cases h₂ : (p, r) = (j, i)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact hy.ne' (by rw [← hvij, heq, dist_self])
    have h := hVsep p r hne h₁ h₂
    rw [heq, dist_self] at h
    linarith only [h, hδ]
  have hEnergy := pointChargeEnergy_le_pair_add_bound q v hij (by positivity : 0 < δ / 2) hVsep
  rw [hvij] at hEnergy
  change pointChargeEnergy q v ≤ q i * q j / dist y (x j) + C / 2 at hEnergy
  have hyBound : q i * q j / dist y (x j) < -(C + 1) := by
    apply (div_lt_iff₀ hy).2
    have h := (lt_div_iff₀ (show 0 < C + 1 by positivity)).1 (hyR.trans_le (min_le_right _ _))
    nlinarith only [h]
  change Function.Injective v ∧ pointChargeEnergy q v < 0
  exact ⟨hvInj, by linarith only [hEnergy, hyBound, hC]⟩

/-- At fixed positions of the other labels, an attractive pair has a
punctured collision neighbourhood entirely in the negative sector. -/
theorem exists_pointCharge_pair_puncturedBall_negative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (hx : Function.Injective x)
    {i j : ι} (hAttr : q i * q j < 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Spatial, 0 < dist y (x j) → dist y (x j) < R →
      Function.update x i y ∈ negativePointChargeSector q := by
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hAttr
  obtain ⟨δ, hδ, hSep⟩ := exists_pos_lower_pairwise_dist x hx hij
  exact ⟨_, pointChargePairRadius_pos q hδ hAttr, fun _ hy hyR =>
    pointChargeSector_update_mem_of_pair_separated_others q x hAttr hδ
      (fun a b _ _ hab => hSep a b hab) hy hyR⟩

private theorem exists_spatial_dist_pos_lt (x : Spatial) {R : ℝ} (hR : 0 < R) :
    ∃ y : Spatial, 0 < dist y x ∧ dist y x < R := by
  let d := SpatialSO3.thirdAxis.val
  have hd : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property
  refine ⟨x + (R / 2) • d, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_of_nonneg (by positivity)]
  exact ⟨by positivity, by linarith⟩

private theorem exists_injective_pointCharge_centres {ι : Type*} [Fintype ι] :
    ∃ x : ι → Spatial, Function.Injective x := by
  obtain ⟨x, hx⟩ := exists_pairwise_separated_labelled_centres (ι := ι) 1
  refine ⟨x, ?_⟩
  intro a b heq
  by_contra h
  have ht : 1 ≤ dist (x a) (x b) := hx h
  rw [heq, dist_self] at ht
  norm_num at ht

theorem negativePointChargeSector_nonempty_of_attractive_pair
    {ι : Type*} [Fintype ι] (q : ι → ℝ) {i j : ι} (hij : q i * q j < 0) :
    (negativePointChargeSector q).Nonempty := by
  classical
  obtain ⟨x, hInj⟩ := exists_injective_pointCharge_centres (ι := ι)
  obtain ⟨R, hR, hNear⟩ := exists_pointCharge_pair_puncturedBall_negative q x hInj hij
  obtain ⟨y, hy, hyR⟩ := exists_spatial_dist_pos_lt (x j) hR
  exact ⟨_, hNear y hy hyR⟩

theorem negativePointChargeSector_nonempty
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (hSum : ∑ i, q i = 0) (hq : q ≠ 0) :
    (negativePointChargeSector q).Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_attractive_pair_of_neutral_nonzero q hSum hq
  exact negativePointChargeSector_nonempty_of_attractive_pair q hij

/-- Moving a zero-charge label preserves the electrostatic energy. -/
theorem pointChargeEnergy_update_of_zero_charge
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (i : ι) (hi : q i = 0) (y : Spatial) :
    pointChargeEnergy q (Function.update x i y) = pointChargeEnergy q x := by
  unfold pointChargeEnergy
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨p, r⟩ _
  by_cases hp : p = i
  · subst p
    simp [hi]
  by_cases hr : r = i
  · subst r
    simp [hi]
  · simp only [Function.update_of_ne hp, Function.update_of_ne hr]

/-- Shrinking a pair attractive for both lists supplies a simultaneous
negative configuration. -/
theorem negativePointChargeSector_inter_nonempty_of_common_attractive_pair
    {ι : Type*} [Fintype ι] (q p : ι → ℝ) {i j : ι} (hq : q i * q j < 0) (hp : p i * p j < 0) :
    (negativePointChargeSector q ∩ negativePointChargeSector p).Nonempty := by
  classical
  obtain ⟨x, hInj⟩ := exists_injective_pointCharge_centres (ι := ι)
  obtain ⟨R, hR, hNear⟩ := exists_pointCharge_pair_puncturedBall_negative q x hInj hq
  obtain ⟨T, hT, hNear'⟩ := exists_pointCharge_pair_puncturedBall_negative p x hInj hp
  obtain ⟨y, hy, hyR⟩ := exists_spatial_dist_pos_lt (x j) (lt_min hR hT)
  exact ⟨_, hNear y hy (hyR.trans_le (min_le_left _ _)), hNear' y hy (hyR.trans_le (min_le_right _ _))⟩

private theorem negativePointChargeSector_inter_nonempty_of_zero_charge_endpoint
    {ι : Type*} [Fintype ι] (q p : ι → ℝ) {i j : ι} (hq : q i * q j < 0) (hp : p i = 0)
    (hP : (negativePointChargeSector p).Nonempty) :
    (negativePointChargeSector q ∩ negativePointChargeSector p).Nonempty := by
  classical
  obtain ⟨x, hx, hPx⟩ := hP
  obtain ⟨R, hR, hNear⟩ := exists_pointCharge_pair_puncturedBall_negative q x hx hq
  obtain ⟨y, hy, hyR⟩ := exists_spatial_dist_pos_lt (x j) hR
  have h := hNear y hy hyR
  exact ⟨Function.update x i y, h, h.1, by rwa [pointChargeEnergy_update_of_zero_charge p x i hp y]⟩

/-- The strict negative sectors of two nonzero neutral charge lists
have a common collision-free configuration. -/
theorem negativePointChargeSector_inter_nonempty
    {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hQ : ∑ i, q i = 0) (hP : ∑ i, p i = 0) (hq : q ≠ 0) (hp : p ≠ 0) :
    (negativePointChargeSector q ∩ negativePointChargeSector p).Nonempty := by
  rcases common_attractive_pair_or_zero_charge_endpoint q p hQ hP hq with
    ⟨i, j, hqAttr, hpAttr⟩ | ⟨i, j, hqAttr, hpZero⟩ | ⟨i, j, hpAttr, hqZero⟩
  · exact negativePointChargeSector_inter_nonempty_of_common_attractive_pair q p hqAttr hpAttr
  · exact negativePointChargeSector_inter_nonempty_of_zero_charge_endpoint q p hqAttr hpZero
      (negativePointChargeSector_nonempty p hP hp)
  · rw [inter_comm]
    exact negativePointChargeSector_inter_nonempty_of_zero_charge_endpoint p q hpAttr hqZero
      (negativePointChargeSector_nonempty q hQ hq)

end Isomerization
