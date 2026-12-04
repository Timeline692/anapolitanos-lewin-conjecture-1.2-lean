import Isomerization.PointChargePairCollarTransport

open Set
open scoped BigOperators unitInterval

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem dist_smul_pointCharge {scale : ℝ} (hScale : 0 ≤ scale) (u v : Spatial) :
    dist (scale • u) (scale • v) = scale * dist u v := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hScale, dist_eq_norm]

/-- The centre electrostatic energy has homogeneity minus one under
positive dilation. -/
theorem pointChargeEnergy_pos_smul {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) {scale : ℝ} (hScale : 0 < scale) :
    pointChargeEnergy q (scale • x) = pointChargeEnergy q x / scale := by
  have hTerm (p : ι × ι) : q p.1 * q p.2 / dist ((scale • x) p.1) ((scale • x) p.2) =
      (q p.1 * q p.2 / dist (x p.1) (x p.2)) / scale := by
    change _ / dist (scale • x p.1) (scale • x p.2) = _
    rw [dist_smul_pointCharge hScale.le, div_div, mul_comm scale]
  simp only [pointChargeEnergy, hTerm, ← Finset.sum_div]
  ring

/-- Each strict compact point-charge arc can be dilated with uniform
separation proportional to the scale and a uniform inverse-scale
negative energy margin. -/
theorem exists_dilated_negativePointChargePath_with_margin
    {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → ℝ) {x y : ι → Spatial}
    (hJoin : JoinedIn (negativePointChargeSector q) x y) :
    ∃ s ε : ℝ, 0 < s ∧ 0 < ε ∧ ∀ scale > (0 : ℝ),
      ∃ p : Path (scale • x) (scale • y), ∀ t,
        (Pairwise fun a b => scale * s ≤ dist (p t a) (p t b)) ∧ pointChargeEnergy q (p t) ≤ -ε / scale := by
  obtain ⟨p, hp⟩ := hJoin
  have hInjective (t : I) : Function.Injective (p t) := (hp t).1
  obtain ⟨s, hs, hSep⟩ := exists_uniform_path_layout_separation p hInjective
  have hTerm (k : ι × ι) :
      Continuous (fun t : I => q k.1 * q k.2 / dist (p t k.1) (p t k.2)) := by
    by_cases hk : k.1 = k.2
    · simpa only [hk, dist_self, div_zero] using
        (continuous_const : Continuous (fun _ : I => (0 : ℝ)))
    · exact continuous_const.div (((continuous_apply k.1).comp p.continuous).dist
        ((continuous_apply k.2).comp p.continuous)) (fun t => dist_ne_zero.mpr (fun h => hk (hInjective t h)))
  have hE : Continuous (fun t : I => pointChargeEnergy q (p t)) :=
    (continuous_finset_sum _ fun k _ => hTerm k).div_const 2
  obtain ⟨t₀, _, hMax⟩ := (isCompact_univ : IsCompact (univ : Set I)).exists_isMaxOn
    univ_nonempty hE.continuousOn
  let ε := -pointChargeEnergy q (p t₀)
  refine ⟨s, ε, hs, neg_pos.mpr (hp t₀).2, fun scale hScale => ?_⟩
  let pScaled : Path (scale • x) (scale • y) :=
    { toFun := fun t => scale • p t
      continuous_toFun := continuous_const.smul p.continuous
      source' := congrArg (scale • ·) p.source
      target' := congrArg (scale • ·) p.target }
  refine ⟨pScaled, fun t => ⟨fun a b hab => ?_, ?_⟩⟩
  · change scale * s ≤ dist (scale • p t a) (scale • p t b)
    rw [dist_smul_pointCharge hScale.le]
    exact mul_le_mul_of_nonneg_left (hSep t hab) hScale.le
  · change pointChargeEnergy q (scale • p t) ≤ -ε / scale
    rw [pointChargeEnergy_pos_smul q (p t) hScale, show -ε = pointChargeEnergy q (p t₀) by exact neg_neg _]
    exact div_le_div_of_nonneg_right (hMax (mem_univ t)) hScale.le

end Isomerization
