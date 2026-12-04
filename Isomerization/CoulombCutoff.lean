import Isomerization.CoulombLp

/-! Comparing Coulomb kernels at two nearby centres. The short-distance
terms have arbitrarily small L^(3/2) norm and the capped remainder has a
uniform Lipschitz bound in the centre. -/

open MeasureTheory Metric

noncomputable section

namespace Isomerization

def cappedCoulomb (r : ℝ) (x a : Spatial) : ℝ :=
  (max r (dist x a))⁻¹

private theorem abs_inv_sub_inv {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u⁻¹ - v⁻¹| = |u - v| / (u * v) := by
  have hid : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp [hu.ne', hv.ne']
  rw [hid, abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm v u]

theorem abs_cappedCoulomb_sub_le {r : ℝ} (hr : 0 < r) (x a b : Spatial) :
    |cappedCoulomb r x a - cappedCoulomb r x b| ≤ dist a b / r ^ 2 := by
  let da := max r (dist x a)
  let db := max r (dist x b)
  have hda : r ≤ da := le_max_left _ _
  have hdb : r ≤ db := le_max_left _ _
  have hdiff : |da - db| ≤ dist a b := calc
    _ ≤ |dist x a - dist x b| := by
      simpa only [da, db, max_comm r] using abs_max_sub_max_le_abs (dist x a) (dist x b) r
    _ ≤ dist a b := by
      simpa only [dist_comm a x, dist_comm b x] using abs_dist_sub_le a b x
  have hden : r ^ 2 ≤ da * db := by
    rw [pow_two]
    exact mul_le_mul hda hdb hr.le (hr.le.trans hda)
  change |da⁻¹ - db⁻¹| ≤ _
  rw [abs_inv_sub_inv (hr.trans_le hda) (hr.trans_le hdb)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hr _) hden).trans
    (div_le_div_of_nonneg_right hdiff (pow_nonneg hr.le _))

theorem lipschitzWith_cappedCoulomb_center {r : ℝ} (hr : 0 < r) (x : Spatial) :
    LipschitzWith ⟨(r ^ 2)⁻¹, inv_nonneg.mpr (pow_nonneg hr.le _)⟩ (cappedCoulomb r x) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  rw [Real.dist_eq, NNReal.coe_mk, mul_comm, ← div_eq_mul_inv]
  exact abs_cappedCoulomb_sub_le hr x a b

theorem abs_invDistance_sub_cappedCoulomb_le {r : ℝ} (hr : 0 < r) {x a : Spatial}
    (h : x ≠ a) : |invDistance x a - cappedCoulomb r x a| ≤ nearCoulomb r (x - a) := by
  by_cases hd : dist x a < r
  · have hb : x - a ∈ ball (0 : Spatial) r := by
      simpa only [mem_ball, dist_zero_right, ← dist_eq_norm] using hd
    rw [invDistance, cappedCoulomb, max_eq_left hd.le,
      abs_of_nonneg (sub_nonneg.mpr (inv_anti₀ (dist_pos.mpr h) hd.le)),
      nearCoulomb, Set.indicator_of_mem hb, ← dist_eq_norm]
    exact sub_le_self _ (inv_nonneg.mpr hr.le)
  · rw [invDistance, cappedCoulomb, max_eq_right (le_of_not_gt hd), sub_self, abs_zero]
    exact nearCoulomb_nonneg r (x - a)

theorem abs_invDistance_sub_le_nearCoulomb {r : ℝ} (hr : 0 < r) {x a b : Spatial}
    (ha : x ≠ a) (hb : x ≠ b) :
    |invDistance x a - invDistance x b| ≤
      nearCoulomb r (x - a) + nearCoulomb r (x - b) + dist a b / r ^ 2 := by
  have heq : invDistance x a - invDistance x b =
      (invDistance x a - cappedCoulomb r x a) +
      (cappedCoulomb r x a - cappedCoulomb r x b) +
      (cappedCoulomb r x b - invDistance x b) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
  rw [abs_sub_comm (cappedCoulomb r x b) (invDistance x b),
    add_right_comm (nearCoulomb r (x - a)) (nearCoulomb r (x - b))]
  exact add_le_add (add_le_add (abs_invDistance_sub_cappedCoulomb_le hr ha)
    (abs_cappedCoulomb_sub_le hr x a b)) (abs_invDistance_sub_cappedCoulomb_le hr hb)

theorem ae_abs_invDistance_sub_le_nearCoulomb {r : ℝ} (hr : 0 < r) (a b : Spatial) :
    ∀ᵐ x : Spatial, |invDistance x a - invDistance x b| ≤
      nearCoulomb r (x - a) + nearCoulomb r (x - b) + dist a b / r ^ 2 := by
  have ha : ∀ᵐ x : Spatial, x ≠ a := by simp [ae_iff]
  have hb : ∀ᵐ x : Spatial, x ≠ b := by simp [ae_iff]
  filter_upwards [ha, hb] with x hxa hxb
  exact abs_invDistance_sub_le_nearCoulomb hr hxa hxb

end Isomerization
