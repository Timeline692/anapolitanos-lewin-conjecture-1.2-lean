import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- An off-diagonal entry bounds the bottom of any symmetric quadratic
form when the diagonal sum is small. Testing basis vectors and a signed
two-axis unit vector gives the quantitative bound. -/
theorem exists_unit_quadratic_le_neg_of_mixed_entry_and_trace
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hSymm : ∀ x y, H x y = H y x)
    (b : ι → E) (hb : Orthonormal ℝ b) {i j : ι} (hij : i ≠ j)
    {d μ : ℝ} (hMixed : d ≤ |H (b i) (b j)|)
    (hTrace : (∑ k, H (b k) (b k)) ≤ 2 * d - (Fintype.card ι : ℝ) * μ) :
    ∃ u : E, ‖u‖ = 1 ∧ H u u ≤ -μ := by
  classical
  by_contra! hNo
  let c := H (b i) (b j)
  let s : ℝ := if 0 ≤ c then -1 else 1
  have hs : s ^ 2 = 1 := by by_cases h : 0 ≤ c <;> simp [s, h]
  have hsCross : s * c = -|c| := by
    by_cases h : 0 ≤ c
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  let w := b i + s • b j
  have hW : ‖w‖ ^ 2 = 2 := by
    simp only [w, norm_add_sq_real, hb.norm_eq_one, one_pow, real_inner_smul_right, hb.inner_eq_zero hij,
      mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_one, sq_abs, hs]
    norm_num
  let k := (Real.sqrt 2)⁻¹
  have hk : 0 ≤ k := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hk2 : k ^ 2 = 1 / 2 := by
    dsimp only [k]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let u := k • w
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, mul_pow, hk2, hW]
    norm_num
  have hQW : H w w = H (b i) (b i) + H (b j) (b j) - 2 * |c| := by
    simp only [w, map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hSymm (b j) (b i)]
    change H (b i) (b i) + s * c + s * (c + s * H (b j) (b j)) =
      H (b i) (b i) + H (b j) (b j) - 2 * |c|
    nlinarith only [hsCross, congrArg (fun a : ℝ => a * H (b j) (b j)) hs]
  have hQU : H u u = (H (b i) (b i) + H (b j) (b j) - 2 * |c|) / 2 := by
    simp only [u, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_two, hk2, hQW]
    ring
  have hPair : 2 * d < (H (b i) (b i) + μ) + (H (b j) (b j) + μ) := by
    have h := hNo u hu
    rw [hQU] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hMixed (by norm_num)) (by linarith only [h])
  have hDiag (l : ι) : 0 ≤ H (b l) (b l) + μ := by
    linarith only [hNo (b l) (hb.norm_eq_one l)]
  have hSubset :
      ∑ l ∈ ({i, j} : Finset ι), (H (b l) (b l) + μ) ≤ ∑ l, (H (b l) (b l) + μ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hDiag l)
  rw [Finset.sum_pair hij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSubset
  linarith only [hSubset, hTrace, hPair]

/-- Under the trace bound by the mixed-entry scale, the negative direction
has magnitude at least that scale divided by the frame dimension. -/
theorem exists_unit_quadratic_le_neg_card_div_of_mixed_entry
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hSymm : ∀ x y, H x y = H y x)
    (b : ι → E) (hb : Orthonormal ℝ b) {i j : ι} (hij : i ≠ j)
    {d : ℝ} (hMixed : d ≤ |H (b i) (b j)|)
    (hTrace : (∑ k, H (b k) (b k)) ≤ d) :
    ∃ u : E, ‖u‖ = 1 ∧ H u u ≤ -(d / (Fintype.card ι : ℝ)) := by
  letI : Nonempty ι := ⟨i⟩
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne' : Fintype.card ι ≠ 0)
  apply exists_unit_quadratic_le_neg_of_mixed_entry_and_trace H hSymm b hb hij hMixed
  rw [mul_div_cancel₀ _ hN]
  linarith only [hTrace]

end Isomerization
