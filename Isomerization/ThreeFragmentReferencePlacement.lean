import Isomerization.MultiClusterFixedShapeBinding

open Set

noncomputable section
namespace Isomerization

/-- Realize the prescribed pair direction and a far spectator in one
literal fixed-shape nuclear configuration. -/
theorem exists_labelled_fixedShape_three_reference_layout
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) :
    ∃ B : ℝ, 0 < B ∧ ∀ d D : ℝ, B ≤ d → B ≤ D → ∀ e : {e : Spatial // ‖e‖ = 1},
      ∃ (Y : Configuration m) (c : ι → Spatial),
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c i = 0 ∧ c j - c i = d • e.val ∧
        dist (c i) (c k) = D ∧ dist (c j) (c k) = d + D := by
  obtain ⟨B, hB, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  refine ⟨B, hB, fun d D hd hD e => ?_⟩
  have hd₀ : 0 ≤ d := hB.le.trans hd
  have hD₀ : 0 ≤ D := hB.le.trans hD
  let c (a : ι) : Spatial := if a = i then 0 else if a = j then d • e.val else -(D • e.val)
  have hi : c i = 0 := if_pos rfl
  have hj : c j = d • e.val := by
    dsimp only [c]
    rw [if_neg hij.symm, if_pos rfl]
  have hk : c k = -(D • e.val) := by simp only [c, if_neg hik.symm, if_neg hjk.symm]
  have hRay : c j - c i = d • e.val := by rw [hj, hi, sub_zero]
  have hPair : dist (c i) (c j) = d := by
    rw [dist_comm, dist_eq_norm, hRay, norm_smul, Real.norm_of_nonneg hd₀, e.property, mul_one]
  have hIK : dist (c i) (c k) = D := by
    rw [hi, hk, dist_zero_left, norm_neg, norm_smul, Real.norm_of_nonneg hD₀, e.property, mul_one]
  have hJK : dist (c j) (c k) = d + D := by
    rw [hj, hk, dist_eq_norm, sub_neg_eq_add, ← add_smul, norm_smul,
      Real.norm_of_nonneg (add_nonneg hd₀ hD₀), e.property, mul_one]
  have hSep : Pairwise fun a b => B ≤ dist (c a) (c b) := by
    intro a b hab
    rcases hCover a with ha | ha | ha <;> rcases hCover b with hb | hb | hb
    all_goals try (exact (hab (ha.trans hb.symm)).elim)
    · rw [ha, hb, hPair]; exact hd
    · rw [ha, hb, hIK]; exact hD
    · rw [ha, hb, dist_comm (c j) (c i), hPair]; exact hd
    · rw [ha, hb, hJK]; exact hd.trans (le_add_of_nonneg_right hD₀)
    · rw [ha, hb, dist_comm (c k) (c i), hIK]; exact hD
    · rw [ha, hb, dist_comm (c k) (c j), hJK]; exact hd.trans (le_add_of_nonneg_right hD₀)
  obtain ⟨Y, hY⟩ := hLayout c hSep
  exact ⟨Y, c, hY, hi, hRay, hIK, hJK⟩

end Isomerization
