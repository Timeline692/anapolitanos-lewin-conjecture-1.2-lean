import Isomerization.SpatialFiniteBallExterior

open Set

noncomputable section
namespace Isomerization

/-- Extend the line from the neutral companion through its charged
partner, using distance from the partner as the parameter. -/
def oppositeNeutralReferenceRay (a b : Spatial) (t : ℝ) : Spatial :=
  a + t • ((dist a b)⁻¹ • (a - b))

theorem continuous_oppositeNeutralReferenceRay (a b : Spatial) :
    Continuous (oppositeNeutralReferenceRay a b) := by
  unfold oppositeNeutralReferenceRay
  fun_prop

theorem dist_oppositeNeutralReferenceRay {a b : Spatial} (hab : a ≠ b) (u v : ℝ) :
    dist (oppositeNeutralReferenceRay a b u) (oppositeNeutralReferenceRay a b v) = |u - v| := by
  let e := (dist a b)⁻¹ • (a - b)
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg), ← dist_eq_norm,
      inv_mul_cancel₀ (dist_ne_zero.mpr hab)]
  change dist (a + u • e) (a + v • e) = _
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

@[simp] theorem oppositeNeutralReferenceRay_zero (a b : Spatial) :
    oppositeNeutralReferenceRay a b 0 = a := by simp [oppositeNeutralReferenceRay]

theorem oppositeNeutralReferenceRay_companion {a b : Spatial} (hab : a ≠ b) :
    oppositeNeutralReferenceRay a b (-dist a b) = b := by
  unfold oppositeNeutralReferenceRay
  rw [smul_smul, neg_mul, mul_inv_cancel₀ (dist_ne_zero.mpr hab), neg_one_smul, neg_sub]
  abel

theorem dist_oppositeNeutralReferenceRay_anchor {a b : Spatial} (hab : a ≠ b) {u : ℝ} (hu : 0 ≤ u) :
    dist (oppositeNeutralReferenceRay a b u) a = u := by
  simpa only [oppositeNeutralReferenceRay_zero, sub_zero, abs_of_nonneg hu] using
    dist_oppositeNeutralReferenceRay hab u 0

theorem dist_oppositeNeutralReferenceRay_companion {a b : Spatial} (hab : a ≠ b) {u : ℝ} (hu : 0 ≤ u) :
    dist (oppositeNeutralReferenceRay a b u) b = u + dist a b := by
  simpa only [oppositeNeutralReferenceRay_companion hab, sub_neg_eq_add,
    abs_of_nonneg (add_nonneg hu dist_nonneg)] using dist_oppositeNeutralReferenceRay hab u (-dist a b)

private theorem one_le_abs_natCast_sub_of_ne {i j : ℕ} (h : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne h with hij | hji
  · have hCast : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    rw [abs_of_nonpos (by linarith only [hCast])]
    linarith only [hCast]
  · have hCast : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    rw [abs_of_nonneg (by linarith only [hCast])]
    linarith only [hCast]

/-- Park the chosen spectator at distance `3 * H` on the inward ray.
All other spectators sit on its opposite half-line, a distance at least
`H` from every point of the inward ray. -/
theorem exists_spectatorLayout_for_oppositeNeutralReferenceRay
    {ι : Type*} [Fintype ι] {a b : Spatial} (hab : a ≠ b) {H : ℝ} (hH : 0 < H) (k : ι) :
    ∃ target : ι → Spatial,
      target k = oppositeNeutralReferenceRay a b (3 * H) ∧
      (∀ j, 3 * H ≤ dist (target j) a) ∧
      (Pairwise fun i j => 2 * H ≤ dist (target i) (target j)) ∧
      ∀ j ≠ k, ∀ u ≥ 0, H ≤ dist (oppositeNeutralReferenceRay a b u) (target j) := by
  classical
  let f := Fintype.equivFin ι
  let t (j : ι) : ℝ := 3 * H + (2 * H) * (f j).val
  let p (j : ι) : ℝ := if j = k then 3 * H else -t j
  let target (j : ι) := oppositeNeutralReferenceRay a b (p j)
  have ht (j : ι) : 3 * H ≤ t j := le_add_of_nonneg_right (by positivity)
  have hNear (j : ι) (hj : j ≠ k) (u : ℝ) (hu : 0 ≤ u) :
      dist (oppositeNeutralReferenceRay a b u) (target j) = u + t j := by
    dsimp only [target, p]
    rw [if_neg hj, dist_oppositeNeutralReferenceRay hab, sub_neg_eq_add,
      abs_of_nonneg (by linarith only [hu, ht j, hH])]
  refine ⟨target, by simp [target, p], ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = k
    · subst j
      simpa only [target, p, if_pos rfl] using
        (dist_oppositeNeutralReferenceRay_anchor hab (show 0 ≤ 3 * H by positivity)).ge
    have hAt := hNear j hj 0 le_rfl
    rw [oppositeNeutralReferenceRay_zero, zero_add] at hAt
    rw [dist_comm, hAt]
    exact ht j
  · intro i j hij
    by_cases hi : i = k
    · subst i
      rw [show target k = oppositeNeutralReferenceRay a b (3 * H) by simp [target, p],
        hNear j hij.symm _ (by positivity)]
      linarith only [hH, ht j]
    by_cases hj : j = k
    · subst j
      rw [dist_comm, show target k = oppositeNeutralReferenceRay a b (3 * H) by simp [target, p],
        hNear i hi _ (by positivity)]
      linarith only [hH, ht i]
    have hIndex := one_le_abs_natCast_sub_of_ne
      (show (f j).val ≠ (f i).val from fun h => hij (f.injective (Fin.ext h.symm)))
    simp only [target, p, if_neg hi, if_neg hj, dist_oppositeNeutralReferenceRay hab]
    rw [show -t i - -t j = (2 * H) * (((f j).val : ℝ) - (f i).val) by dsimp only [t]; ring,
      abs_mul, abs_of_nonneg (show 0 ≤ 2 * H by positivity)]
    exact le_mul_of_one_le_right (by positivity) hIndex
  · intro j hj u hu
    rw [hNear j hj u hu]
    linarith only [ht j, hH, hu]

end Isomerization
