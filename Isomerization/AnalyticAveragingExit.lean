import Isomerization.BufferedLeadingZeroExit
import Mathlib.Analysis.Analytic.Order

open Set Filter Topology

noncomputable section
namespace Isomerization

private theorem tendsto_div_pow_at_right_of_analyticAt
    {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hNonzero : analyticOrderAt f 0 ≠ ⊤) :
    ∃ a : ℝ, a ≠ 0 ∧
      Tendsto (fun t => f t / t ^ analyticOrderNatAt f 0)
        (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  obtain ⟨g, hg, hg₀, hEq⟩ := hf.analyticOrderAt_ne_top.mp hNonzero
  refine ⟨g 0, hg₀, ?_⟩
  have hLimit : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (g 0)) :=
    hg.continuousAt.continuousWithinAt
  refine hLimit.congr' ?_
  filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))] with t ht hPos
  rw [ht, sub_zero, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hPos.ne')]

/-- If a finite family of real analytic restrictions has zero positive-weight
average, a nonzero germ forces a strictly negative directional leading term. -/
theorem exists_negative_leadingTerm_of_analytic_weighted_sum_zero
    {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hf : ∀ i, AnalyticAt ℝ (f i) 0)
    (hNonzero : ∃ i, analyticOrderAt (f i) 0 ≠ ⊤)
    (hSum : ∀ t, ∑ i, w i * f i t = 0) :
    ∃ (i : ι) (a : ℝ), a < 0 ∧
      Tendsto (fun t => f i t / t ^ analyticOrderNatAt (f i) 0)
        (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  classical
  by_contra hNeg
  have hLead (i : ι) (hNZ : analyticOrderAt (f i) 0 ≠ ⊤) :
      ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < f i t := by
    obtain ⟨a, ha, hLimit⟩ := tendsto_div_pow_at_right_of_analyticAt (hf i) hNZ
    have haPos : 0 < a := lt_of_le_of_ne
      (le_of_not_gt fun h => hNeg ⟨i, a, h, hLimit⟩) ha.symm
    filter_upwards [(tendsto_order.mp hLimit).1 0 haPos,
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))] with t ht hPos
    exact (div_pos_iff_of_pos_right (pow_pos hPos _)).mp ht
  have hPositive (i : ι) : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 ≤ f i t := by
    by_cases hi : analyticOrderAt (f i) 0 = ⊤
    · exact ((analyticOrderAt_eq_top.mp hi).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.symm.le
    · exact (hLead i hi).mono fun _ h => h.le
  obtain ⟨i, hi⟩ := hNonzero
  have hAll : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ j, 0 ≤ f j t :=
    eventually_all.mpr hPositive
  obtain ⟨t, ht, htStrict⟩ := (hAll.and (hLead i hi)).exists
  have hSumPos : 0 < ∑ j, w j * f j t :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (ht j))
      ⟨i, Finset.mem_univ i, mul_pos (hw i) htStrict⟩
  exact hSumPos.ne' (hSum t)

/-- Apply the analytic averaging criterion at an angular zero, preserving the
strict buffer from the next-order physical coefficient along the exit arc. -/
theorem exists_negativeArc_of_analytic_weighted_sum_zero
    {ι A : Type*} [Fintype ι] [TopologicalSpace A] {x : A}
    (γ : ι → ℝ → A) (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hγ : ∀ i, Continuous (γ i)) (hγ₀ : ∀ i, γ i 0 = x)
    (H B : A → ℝ) (hB : Continuous B) (hH₀ : H x = 0) (hB₀ : B x < 0)
    (hAn : ∀ i, AnalyticAt ℝ (fun t => H (γ i t)) 0)
    (hNonzero : ∃ i, analyticOrderAt (fun t => H (γ i t)) 0 ≠ ⊤)
    (hSum : ∀ t, ∑ i, w i * H (γ i t) = 0) :
    ∃ y, ∃ p : Path x y, (∀ t, H (p t) ≤ 0) ∧ H y < 0 ∧ ∀ t, B (p t) < 0 := by
  obtain ⟨i, a, ha, hJet⟩ :=
    exists_negative_leadingTerm_of_analytic_weighted_sum_zero (fun i t => H (γ i t))
      w hw hAn hNonzero hSum
  have hexit := exists_negativeArc_of_directionalLeadingTerm (γ i) (hγ i) H B hB
    (hγ₀ i ▸ hH₀) (hγ₀ i ▸ hB₀) _ ha hJet
  obtain ⟨T, _, p, hNonpositive, hStrict, hBuffer⟩ := hexit
  have h : ∃ p : Path (γ i 0) (γ i T),
      (∀ t, H (p t) ≤ 0) ∧ H (γ i T) < 0 ∧ ∀ t, B (p t) < 0 :=
    ⟨p, hNonpositive, hStrict, hBuffer⟩
  exact ⟨γ i T, hγ₀ i ▸ h⟩

end Isomerization
