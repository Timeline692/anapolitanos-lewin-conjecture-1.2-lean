import Isomerization.ClosePairNeutralReferenceRay

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 6500000 in
/-- A strictly bound neutral pair can be placed at any prescribed
minimum pair distance. -/
theorem exists_inducedClosePair_neutral_strict_template
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) (R : ℝ) :
    ∃ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      R ≤ dist (c a) (c b) ∧
      groundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b}) <
        fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
          fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons := by
  obtain ⟨δ, T, hδ, hT, hRay⟩ := exists_inducedClosePair_neutral_reference_ray m ν hν Q hab hOpt 1 zero_lt_one
  obtain ⟨B, _, hLayout⟩ := exists_labelled_fixedShape_pairRay_layout m ν Q hab
  let z := max T (max B R)
  let r := z ^ (16 : ℕ)
  have hzT : T ≤ z := le_max_left _ _
  have hzB : B ≤ z := (le_max_left _ _).trans (le_max_right _ _)
  have hzR : R ≤ z := (le_max_right _ _).trans (le_max_right _ _)
  have hz : 1 ≤ z := hT.trans hzT
  have hzr : z ≤ r := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ (16 : ℕ))
  have hr : 0 < r := zero_lt_one.trans_le (hz.trans hzr)
  obtain ⟨e, hDir⟩ := hRay z hzT
  have hNorm : ‖r • e.val‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_of_nonneg hr.le]
  obtain ⟨Y, c, hSep, _, hY⟩ := hLayout (r • e.val) (hNorm.symm ▸ hzB.trans hzr)
  have hDist : dist (c a) (c b) = r := by rw [dist_comm, dist_eq_norm, hSep, hNorm]
  have hPair := (hDir Y c hY hSep).2.trans_le (sub_le_self _ (div_nonneg hδ.le (by positivity)))
  exact ⟨Y, c, hY, hDist.symm ▸ hzR.trans hzr, hPair⟩

end Isomerization
