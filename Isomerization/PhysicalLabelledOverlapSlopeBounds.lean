import Isomerization.PhysicalLabelledOverlapCutoff
import Isomerization.PhysicalOverlapUniformGraph

open Filter MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- All labelled centre placements are translates of one fixed product cutoff. -/
theorem labelledPhysicalOverlapCutoff_eq_translate_zero (L : ℝ) (c : Positions n) :
    labelledPhysicalOverlapCutoff L c = fun x => labelledPhysicalOverlapCutoff L 0 (x - c) := by
  funext x
  change (∏ i : Fin n, ballPartition L (c i) false (x i)) =
    ∏ i : Fin n, ballPartition L 0 false (x i - c i)
  exact Finset.prod_congr rfl fun i _ => by simp only [ballPartition, Function.comp_apply, sub_zero]

theorem fderiv_labelledPhysicalOverlapCutoff_eq_translate_zero (L : ℝ) (c x : Positions n) :
    fderiv ℝ (labelledPhysicalOverlapCutoff L c) x =
      fderiv ℝ (labelledPhysicalOverlapCutoff L 0) (x - c) := by
  rw [labelledPhysicalOverlapCutoff_eq_translate_zero]
  simp only [sub_eq_add_neg, fderiv_comp_add_right]

/-- The coordinate cutoff slope has a common pointwise and L² bound over
all centre positions; only the radius and the coordinate are fixed. -/
theorem exists_uniform_labelledPhysicalOverlapCutoff_coordinateSlope {L : ℝ} (hL : 0 < L)
    (i : Fin n) (j : Fin 3) :
    ∃ M : ℝ, (∀ c x : Positions n, ‖fderiv ℝ (labelledPhysicalOverlapCutoff L c) x
      (coordinateDirection i j)‖ ≤ M) ∧ UniformL2Bound volume (fun c : Positions n =>
        fun x => fderiv ℝ (labelledPhysicalOverlapCutoff L c) x (coordinateDirection i j)) := by
  let e := coordinateDirection i j
  let q₀ (x : Positions n) := fderiv ℝ (labelledPhysicalOverlapCutoff L 0) x e
  have hqc : Continuous q₀ := ((contDiff_labelledPhysicalOverlapCutoff L (0 : Positions n)).continuous_fderiv
    (by simp)).clm_apply continuous_const
  have hqSupp : HasCompactSupport q₀ := (hasCompactSupport_labelledPhysicalOverlapCutoff hL
    (0 : Positions n)).fderiv_apply ℝ e
  obtain ⟨M, hM⟩ := hqSupp.exists_bound_of_continuous hqc
  obtain ⟨D, hD⟩ : UniformL2Bound volume (fun _ : Positions n => q₀) :=
    UniformL2Bound.of_memLp (hqc.memLp_of_hasCompactSupport hqSupp)
  refine ⟨M, fun c x => ?_, D, fun c => ?_⟩
  · rw [fderiv_labelledPhysicalOverlapCutoff_eq_translate_zero]
    exact hM (x - c)
  · have hEq : (fun x => fderiv ℝ (labelledPhysicalOverlapCutoff L c) x e) =
        q₀ ∘ (fun x => x + -c) := by
      funext x
      rw [fderiv_labelledPhysicalOverlapCutoff_eq_translate_zero]
      simp only [q₀, Function.comp_apply, sub_eq_add_neg]
    change AEStronglyMeasurable (fun x => fderiv ℝ (labelledPhysicalOverlapCutoff L c) x e) volume ∧
      eLpNorm (fun x => fderiv ℝ (labelledPhysicalOverlapCutoff L c) x e) 2 volume ≤ D
    rw [hEq]
    exact ⟨(hD c).1.comp_quasiMeasurePreserving (measurePreserving_add_right volume (-c)).quasiMeasurePreserving,
      (eLpNorm_comp_measurePreserving (hD c).1 (measurePreserving_add_right volume (-c))).trans_le (hD c).2⟩

namespace UniformL2Bound

/-- A measure-preserving change of variables can be chosen independently at each index. -/
theorem comp_measurePreserving_family {I X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {f : I → Y → E}
    (h : UniformL2Bound ν f) {r : I → X → Y} (hr : ∀ k, MeasurePreserving (r k) μ ν) :
    UniformL2Bound μ (fun k x => f k (r k x)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun k => ⟨(hC k).1.comp_quasiMeasurePreserving (hr k).quasiMeasurePreserving,
    (eLpNorm_comp_measurePreserving (hC k).1 (hr k)).trans_le (hC k).2⟩⟩

/-- The summation labels may vary with the index as long as their number is bounded. -/
theorem sum_varying {I J X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : I × J → X → E} (h : UniformL2Bound μ f)
    (S : I → Finset J) (N : ℕ) (hN : ∀ k, (S k).card ≤ N) :
    UniformL2Bound μ (fun k x => ∑ j ∈ S k, f (k, j) x) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨(N : ℝ≥0) * C, fun k => ⟨Finset.aestronglyMeasurable_fun_sum _ (fun j _ => (hC (k, j)).1), ?_⟩⟩
  calc
    _ ≤ ∑ j ∈ S k, eLpNorm (f (k, j)) 2 μ := by
      change eLpNorm (fun x => ∑ j ∈ S k, f (k, j) x) 2 μ ≤ _
      rw [show (fun x => ∑ j ∈ S k, f (k, j) x) = ∑ j ∈ S k, f (k, j) from
        funext fun x => (Finset.sum_apply x (S k) (fun j => f (k, j))).symm]
      exact eLpNorm_sum_le (fun j _ => (hC (k, j)).1) (by norm_num)
    _ ≤ ∑ _j ∈ S k, (C : ℝ≥0∞) := Finset.sum_le_sum fun j _ => (hC (k, j)).2
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
      exact mul_le_mul_right' (Nat.cast_le.mpr (hN k)) _

end UniformL2Bound

private theorem uniformL2Bound_coreMass {I : Type*} (ψ : I → FermionFormCore n)
    {B : ℝ} (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B) (t : Spins n) :
    UniformL2Bound volume (fun k => (ψ k).val t) :=
  UniformL2Bound.of_lp (fun k => formCoreGraph n (ψ k) (t, none))
    (fun k => (PiLp.norm_apply_le _ _).trans (hB k)) (fun k => formCoreGraph_massEntry (ψ k) t)

private theorem uniformL2Bound_coreDerivative {I : Type*} (ψ : I → FermionFormCore n)
    {B : ℝ} (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B) (t : Spins n) (i : Fin n) (j : Fin 3) :
    UniformL2Bound volume (fun k x => fderiv ℝ ((ψ k).val t) x (coordinateDirection i j)) :=
  UniformL2Bound.of_lp (fun k => formCoreGraph n (ψ k) (t, some (i, j)))
    (fun k => (PiLp.norm_apply_le _ _).trans (hB k)) (fun k => formCoreGraph_derivativeEntry (ψ k) t i j)

/-- The physical numerator and denominator slopes have uniform L² bounds
when the labelled centres and the finite shifts vary. -/
theorem uniformL2Bound_labelledPhysicalOverlapSlopes {I : Type*} {L : ℝ} (hL : 0 < L)
    (T : I → Finset (Positions n)) (N : ℕ) (hT : ∀ k, (T k).card ≤ N)
    (c : I → Positions n) (ψ : I → FermionFormCore n) {B : ℝ}
    (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B)
    (δ : I → ℝ) (hδ : ∀ k, 0 < δ k) (hδ₁ : ∀ k, δ k ≤ 1)
    (d : I → Positions n → ℝ) (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hdBound : ∀ k x v, ‖fderiv ℝ (d k) x v‖ ≤
      ∑ s ∈ T k, ‖fderiv ℝ (fun y => labelledPhysicalOverlapCutoff L (c k) y *
        regularizedSpinAmplitude (δ k) (ψ k).val y) (x + s) v‖)
    (i : Fin n) (j : Fin 3) :
    UniformL2Bound volume
        (fun k x => fderiv ℝ (regularizedSpinAmplitude (δ k) (ψ k).val) x (coordinateDirection i j)) ∧
      UniformL2Bound volume (fun k x => fderiv ℝ (d k) x (coordinateDirection i j)) := by
  let e := coordinateDirection i j
  let θ (k : I) := labelledPhysicalOverlapCutoff L (c k)
  let b (k : I) := regularizedSpinAmplitude (δ k) (ψ k).val
  let v (k : I) (x : Positions n) := ∑ t, ‖(ψ k).val t x‖
  let w (k : I) (x : Positions n) := ∑ t, ‖fderiv ℝ ((ψ k).val t) x e‖
  let q (k : I) (x : Positions n) := fderiv ℝ (θ k) x e
  let a (k : I) (x : Positions n) := θ k x * b k x
  have hψ (k : I) (t : Spins n) : ContDiff ℝ ∞ ((ψ k).val t) := ((ψ k).property.2 t).1
  have hb (k : I) : ContDiff ℝ ∞ (b k) := contDiff_regularizedSpinAmplitude (hδ k).ne' (hψ k)
  have hθ (k : I) : ContDiff ℝ ∞ (θ k) := contDiff_labelledPhysicalOverlapCutoff L (c k)
  have hv : UniformL2Bound volume v := UniformL2Bound.sum Finset.univ (fun t _ =>
    (uniformL2Bound_coreMass ψ hB t).norm)
  have hw : UniformL2Bound volume w := UniformL2Bound.sum Finset.univ (fun t _ =>
    (uniformL2Bound_coreDerivative ψ hB t i j).norm)
  have hbL2 : UniformL2Bound volume (fun k x => fderiv ℝ (b k) x e) := by
    refine hw.mono_real (fun k => (((hb k).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable) fun k => Eventually.of_forall fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1
    exact (norm_fderiv_regularizedSpinAmplitude_sq_le (hδ k).ne' (hψ k) x e).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))
  obtain ⟨M, hM, hq⟩ := exists_uniform_labelledPhysicalOverlapCutoff_coordinateSlope hL i j
  have hqL2 : UniformL2Bound volume q := hq.comp c
  have haL2 : UniformL2Bound volume (fun k x => fderiv ℝ (a k) x e) := by
    refine ((hqL2.norm.add (hv.const_mul M)).add hw).mono_real
      (fun k => ((((hθ k).mul (hb k)).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable) fun k => Eventually.of_forall fun x => ?_
    have hBase := norm_fderiv_cutoff_regularizedSpinAmplitude_le (hδ k) (hψ k)
      ((hθ k).differentiable (by simp)) (fun y => (labelledPhysicalOverlapCutoff_unit_interval L (c k) y).1)
      (fun y => (labelledPhysicalOverlapCutoff_unit_interval L (c k) y).2) x e
    change ‖fderiv ℝ (a k) x e‖ ≤ ‖q k x‖ + M * v k x + w k x
    change ‖fderiv ℝ (a k) x e‖ ≤ ‖q k x‖ * (δ k + v k x) + w k x at hBase
    rw [mul_add] at hBase
    exact hBase.trans (add_le_add_right (add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) (hδ₁ k))
      (mul_le_mul_of_nonneg_right (hM (c k) x) (Finset.sum_nonneg fun _ _ => norm_nonneg _))) _)
  have hShift : UniformL2Bound volume (fun k : I × Positions n => fun x =>
      ‖fderiv ℝ (a k.1) (x + k.2) e‖) :=
    (haL2.norm.comp Prod.fst).comp_measurePreserving_family (fun k => measurePreserving_add_right volume k.2)
  have hdL2 : UniformL2Bound volume (fun k x => fderiv ℝ (d k) x e) :=
    (hShift.sum_varying T N hT).mono_real (fun k => (((hd k).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable) fun k => Eventually.of_forall fun x => hdBound k x e
  exact ⟨hbL2, hdL2⟩

end Isomerization
