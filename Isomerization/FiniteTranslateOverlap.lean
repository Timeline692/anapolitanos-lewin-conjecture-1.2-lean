import Isomerization.CoreTranslationBound
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace Isomerization

/-- The common amplitude retained after imposing each of the finite translates. -/
def finiteTranslateOverlap {n : ℕ} (T : Finset (Positions n)) (hT : T.Nonempty)
    (a : Positions n → ℝ) (x : Positions n) : ℝ :=
  T.inf' hT (fun s => a (x + s))

theorem measurable_finiteTranslateOverlap {n : ℕ} (T : Finset (Positions n)) (hT : T.Nonempty)
    (a : Positions n → ℝ) (ha : Measurable a) : Measurable (finiteTranslateOverlap T hT a) := by
  have h : Measurable (T.inf' hT (fun s x => a (x + s))) :=
    Finset.inf'_induction (p := Measurable) hT _ (fun _ hf _ hg => hf.inf hg)
      (fun _ _ => ha.comp (measurable_id.add measurable_const))
  have hEq : (T.inf' hT (fun s x => a (x + s))) = finiteTranslateOverlap T hT a :=
    funext (Finset.inf'_apply hT _)
  rwa [hEq] at h

private theorem integrable_sq_of_memLp_two {n : ℕ} (a : Positions n → ℝ)
    (ha : MemLp a 2 volume) : Integrable (fun x => a x ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha

/-- A normalized L² amplitude converts a squared L² translation estimate
into the corresponding L¹ density translation estimate. -/
theorem integral_abs_density_translate_sub_le {n : ℕ} (a : Positions n → ℝ)
    (ha : MemLp a 2 volume) (hMass : (∫ x, a x ^ 2) ≤ 1)
    (s : Positions n) (K : ℝ) (hK : 0 ≤ K)
    (hShift : (∫ x, (a (x + s) - a x) ^ 2) ≤ K ^ 2 * ‖s‖ ^ 2) :
    (∫ x, |a (x + s) ^ 2 - a x ^ 2|) ≤ 2 * K * ‖s‖ := by
  let aₛ (x : Positions n) := a (x + s)
  let f (x : Positions n) := aₛ x - a x
  let g (x : Positions n) := aₛ x + a x
  have haₛ : MemLp aₛ 2 volume := ha.comp_measurePreserving (measurePreserving_add_right volume s)
  have hf : MemLp f 2 volume := haₛ.sub ha
  have hg : MemLp g 2 volume := haₛ.add ha
  have hi := integrable_sq_of_memLp_two a ha
  have hiₛ := integrable_sq_of_memLp_two aₛ haₛ
  have hG : (∫ x, g x ^ 2) ≤ 4 := calc
    _ ≤ ∫ x, 2 * aₛ x ^ 2 + 2 * a x ^ 2 := integral_mono
      (integrable_sq_of_memLp_two g hg) ((hiₛ.const_mul 2).add (hi.const_mul 2))
      (fun x => by dsimp only [g]; nlinarith [sq_nonneg (aₛ x - a x)])
    _ = 4 * (∫ x, a x ^ 2) := by
      rw [integral_add (hiₛ.const_mul 2) (hi.const_mul 2), integral_const_mul, integral_const_mul]
      have h : (∫ x, aₛ x ^ 2) = ∫ x, a x ^ 2 :=
        integral_add_right_eq_self (fun x => a x ^ 2) s
      rw [h]
      ring
    _ ≤ 4 := by linarith only [hMass]
  have hFRoot : √(∫ x, f x ^ 2) ≤ K * ‖s‖ := by
    refine (Real.sqrt_le_sqrt hShift).trans_eq ?_
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg hK (norm_nonneg _))]
  have hGRoot : √(∫ x, g x ^ 2) ≤ 2 :=
    (Real.sqrt_le_sqrt hG).trans_eq (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  calc
    _ = ∫ x, ‖f x‖ * ‖g x‖ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
      congr 1
      dsimp only [f, g, aₛ]
      ring
    _ ≤ √(∫ x, f x ^ 2) * √(∫ x, g x ^ 2) := by
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (f := f) (g := g) (μ := volume) (by simpa using hf) (by simpa using hg)
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h
    _ ≤ (K * ‖s‖) * 2 :=
      mul_le_mul hFRoot hGRoot (Real.sqrt_nonneg _) (mul_nonneg hK (norm_nonneg _))
    _ = _ := by ring

/-- The overlap of all translates loses at most the sum of their L¹ density
translation costs from the original mass. -/
theorem finiteTranslateOverlap_sq_integral_ge {n : ℕ} (T : Finset (Positions n)) (h₀ : 0 ∈ T)
    (a : Positions n → ℝ) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (ha₂ : MemLp a 2 volume)
    (cost : Positions n → ℝ)
    (hCost : ∀ s ∈ T, (∫ x, |a (x + s) ^ 2 - a x ^ 2|) ≤ cost s) :
    (∫ x, a x ^ 2) - ∑ s ∈ T, cost s ≤
      ∫ x, finiteTranslateOverlap T ⟨0, h₀⟩ a x ^ 2 := by
  let d := finiteTranslateOverlap T ⟨0, h₀⟩ a
  let g (s x : Positions n) := |a (x + s) ^ 2 - a x ^ 2|
  have hd (x : Positions n) : 0 ≤ d x :=
    Finset.le_inf' _ _ (fun s _ => ha₀ (x + s))
  have hda (x : Positions n) : d x ≤ a x := by
    simpa only [add_zero] using
      Finset.inf'_le (f := fun s => a (x + s)) h₀
  have haI := integrable_sq_of_memLp_two a ha₂
  have hdI : Integrable (fun x => d x ^ 2) := haI.mono'
    (((measurable_finiteTranslateOverlap T ⟨0, h₀⟩ a ha).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (hd x) (ha₀ x)).2 (hda x))
  have hg (s : Positions n) : Integrable (g s) :=
    (((measurePreserving_add_right volume s).integrable_comp_of_integrable haI).sub haI).abs
  have hPoint (x : Positions n) : a x ^ 2 - d x ^ 2 ≤ ∑ s ∈ T, g s x := by
    obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_inf' (s := T) ⟨0, h₀⟩ (fun s => a (x + s))
    change d x = a (x + s) at heq
    rw [heq]
    calc
      _ ≤ |a x ^ 2 - a (x + s) ^ 2| := le_abs_self _
      _ = g s x := abs_sub_comm _ _
      _ ≤ _ := Finset.single_le_sum (f := fun j => g j x) (fun j _ => abs_nonneg _) hs
  have hI := integral_mono (haI.sub hdI) (integrable_finset_sum _ (fun s _ => hg s)) hPoint
  rw [integral_sub' haI hdI, integral_finset_sum _ (fun s _ => hg s)] at hI
  have hc := (Finset.sum_le_sum (fun s hs => hCost s hs) :
    (∑ s ∈ T, ∫ x, g s x) ≤ ∑ s ∈ T, cost s)
  linarith only [hI.trans hc]

/-- Overlap mass with a translation bound of the form supplied by an H¹
directional estimate. -/
theorem finiteTranslateOverlap_sq_integral_ge_of_L2_translation {n : ℕ}
    (T : Finset (Positions n)) (h₀ : 0 ∈ T)
    (a : Positions n → ℝ) (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (ha₂ : MemLp a 2 volume)
    (p K : ℝ) (hK : 0 ≤ K) (hMass : p ≤ ∫ x, a x ^ 2) (hNorm : (∫ x, a x ^ 2) ≤ 1)
    (hShift : ∀ s ∈ T, (∫ x, (a (x + s) - a x) ^ 2) ≤ K ^ 2 * ‖s‖ ^ 2) :
    p - 2 * K * (∑ s ∈ T, ‖s‖) ≤ ∫ x, finiteTranslateOverlap T ⟨0, h₀⟩ a x ^ 2 := by
  have h := finiteTranslateOverlap_sq_integral_ge T h₀ a ha ha₀ ha₂ (fun s => 2 * K * ‖s‖)
    (fun s hs => integral_abs_density_translate_sub_le a ha₂ hNorm s K hK (hShift s hs))
  rw [← Finset.mul_sum] at h
  exact (sub_le_sub_right hMass _).trans h

end Isomerization
