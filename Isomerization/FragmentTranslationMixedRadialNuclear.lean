import Isomerization.FragmentTranslationMixedRadialElectronic
import Isomerization.CoulombHessianRadialComparison

open Metric
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem fragmentTranslationCutoff_rigid_nucleus {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) {k : ι} {z : Spatial}
    (hz : dist z (c k) ≤ r / 8) (a : ι) :
    fragmentTranslationCutoff r (c a) z = if k = a then 1 else 0 := by
  by_cases h : k = a
  · subst a
    rw [if_pos rfl]
    exact (ballPartition_on_inner (show 0 < r / 8 by positivity) hz).1
  · rw [if_neg h]
    have ht := dist_triangle (c k) z (c a)
    rw [dist_comm (c k) z] at ht
    exact (ballPartition_on_outer (show 0 < r / 8 by positivity)
      (show 2 * (r / 8) ≤ dist z (c a) by linarith only [hSep k a h, hz, ht, hr])).1

private theorem sum_le_term_of_nonpos {I : Type*} [Fintype I] (f : I → ℝ) (i : I)
    (hf : ∀ j, f j ≤ 0) : ∑ j, f j ≤ f i := by
  classical
  calc
    _ ≤ ∑ j : I, if j = i then f i else 0 := by
      apply Finset.sum_le_sum
      intro j _
      split_ifs with h
      · exact le_of_eq (congrArg f h)
      · exact hf j
    _ = _ := by simp

omit [Fintype ι] in
/-- At closest distinct centres that each contain a nucleus, every nuclear
term in the mixed radial entry is nonpositive. At least one unordered
cross pair contributes at most `-1 / (32 * r^3)`. -/
theorem fragmentTranslationMixedRadialNuclearKernel_le_neg
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hCore : ∀ i, dist (Y.val i) (c (ν i)) ≤ r / 8)
    {a b : ι} (hab : a ≠ b) (hClosest : dist (c a) (c b) = r)
    (ha : ∃ i, ν i = a) (hb : ∃ j, ν j = b) :
    fragmentTranslationMixedRadialNuclearKernel m Y r (c a) (c b) (r⁻¹ • (c a - c b)) ≤
      -(1 / (32 * r ^ 3)) := by
  classical
  let e := r⁻¹ • (c a - c b)
  let d := 1 / (32 * r ^ 3)
  let H (i j : Fin m.nuclei) :=
    fragmentTranslationMixedRadialPair r (c a) (c b) e (Y.val i) (Y.val j)
  let f (i j : Fin m.nuclei) :=
    moleculeCoulombPairCharge m m.electrons (.inl i) (.inl j) * H i j
  have hCut (k : ι) (i : Fin m.nuclei) :
      fragmentTranslationCutoff r (c k) (Y.val i) = if ν i = k then 1 else 0 :=
    fragmentTranslationCutoff_rigid_nucleus hr c hSep (hCore i) k
  have hPairFactor (i j : Fin m.nuclei) :
      fragmentTranslationRelativeCutoff r (c a) (Y.val i) (Y.val j) *
        fragmentTranslationRelativeCutoff r (c b) (Y.val i) (Y.val j) =
      if (ν i = a ∧ ν j = b) ∨ (ν i = b ∧ ν j = a) then -1 else 0 := by
    simp only [fragmentTranslationRelativeCutoff, hCut]
    by_cases hia : ν i = a
    · have hib : ν i ≠ b := hia.trans_ne hab
      by_cases hjb : ν j = b
      · have hja : ν j ≠ a := hjb.trans_ne hab.symm
        norm_num [hia, hib, hja, hjb, hab, hab.symm]
      · by_cases hja : ν j = a <;> norm_num [hia, hib, hja, hjb, hab, hab.symm]
    · by_cases hib : ν i = b
      · by_cases hja : ν j = a
        · have hjb : ν j ≠ b := hja.trans_ne hab
          norm_num [hia, hib, hja, hjb, hab, hab.symm]
        · by_cases hjb : ν j = b <;> norm_num [hia, hib, hja, hjb, hab, hab.symm]
      · by_cases hja : ν j = a <;> by_cases hjb : ν j = b <;>
          norm_num [hia, hib, hja, hjb, hab, hab.symm]
  have hCross (i j : Fin m.nuclei) (hi : ν i = a) (hj : ν j = b) :
      d ≤ radialCoulombForceFirst e (Y.val i - Y.val j) := by
    have hi' := hCore i
    have hj' := hCore j
    rw [hi] at hi'
    rw [hj] at hj'
    exact (radialCoulombForceFirst_lower_near_two_centres (c a) (c b) _ _ hr hClosest hi' hj').2
  have hOrient (i j : Fin m.nuclei) (h : (ν i = a ∧ ν j = b) ∨ (ν i = b ∧ ν j = a)) :
      H i j ≤ -d := by
    rw [show H i j = fragmentTranslationMixedRadialPair r (c a) (c b) e (Y.val i) (Y.val j) from rfl,
      fragmentTranslationMixedRadialPair, hPairFactor, if_pos h, neg_one_mul]
    apply neg_le_neg
    rcases h with h | h
    · exact hCross i j h.1 h.2
    · rw [show Y.val i - Y.val j = -(Y.val j - Y.val i) by abel]
      rw [radialCoulombForceFirst_neg_sep]
      exact hCross j i h.2 h.1
  have hWeight (i j : Fin m.nuclei) :
      0 ≤ moleculeCoulombPairCharge m m.electrons (.inl i) (.inl j) := by
    simp only [moleculeCoulombPairCharge]
    split_ifs <;> positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf (i j : Fin m.nuclei) : f i j ≤ 0 := by
    by_cases h : (ν i = a ∧ ν j = b) ∨ (ν i = b ∧ ν j = a)
    · exact mul_nonpos_of_nonneg_of_nonpos (hWeight i j)
        ((hOrient i j h).trans (neg_nonpos.mpr hd))
    · simp only [f, H, fragmentTranslationMixedRadialPair, hPairFactor, if_neg h, zero_mul, mul_zero, le_refl]
  have hStrong (i j : Fin m.nuclei) (hij : i < j)
      (h : (ν i = a ∧ ν j = b) ∨ (ν i = b ∧ ν j = a)) : f i j ≤ -d := by
    have hi : (1 : ℝ) ≤ (m.charge i : ℝ) := by exact_mod_cast Nat.succ_le_iff.2 (m.positive i)
    have hj : (1 : ℝ) ≤ (m.charge j : ℝ) := by exact_mod_cast Nat.succ_le_iff.2 (m.positive j)
    have hw : 1 ≤ moleculeCoulombPairCharge m m.electrons (.inl i) (.inl j) := by
      rw [moleculeCoulombPairCharge, if_pos hij]
      simpa only [one_mul] using mul_le_mul hi hj (by norm_num) (by positivity)
    calc
      f i j ≤ moleculeCoulombPairCharge m m.electrons (.inl i) (.inl j) * (-d) :=
        mul_le_mul_of_nonneg_left (hOrient i j h) (hWeight i j)
      _ ≤ 1 * (-d) := mul_le_mul_of_nonpos_right hw (neg_nonpos.mpr hd)
      _ = -d := one_mul _
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hij : i ≠ j := by
    intro he
    exact hab (hi.symm.trans ((congrArg ν he).trans hj))
  obtain ⟨k, l, hkl, hklLabel⟩ : ∃ k l, k < l ∧ ((ν k = a ∧ ν l = b) ∨ (ν k = b ∧ ν l = a)) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, Or.inl ⟨hi, hj⟩⟩
    · exact ⟨j, i, h, Or.inr ⟨hj, hi⟩⟩
  change (∑ i, ∑ j, f i j) ≤ -d
  exact ((sum_le_term_of_nonpos (fun i => ∑ j, f i j) k
    (fun i => Finset.sum_nonpos fun j _ => hf i j)).trans
    (sum_le_term_of_nonpos (f k) l (hf k))).trans (hStrong k l hkl hklLabel)

end Isomerization
