import Isomerization.MultiClusterBoundaryMerge
import Isomerization.TwoClusterIonicBoundary
import Isomerization.SpatialSO3Fibres

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- Two oppositely charged fragments in an optimal allocation bind at
their assigned electron count. Moving the spectator clusters farther
away gives strict approximants to the original labelled boundary point. -/
theorem multiClusterBoundary_mem_strictClosure_of_oppositeCharges
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ d, Configuration (nuclearFragment m (nuclearClusterLabel x) d))
    (hQ : ∀ d j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) d j, d.out) = ↑((Q d).val j))
    (q : ElectronAllocation (NuclearClusterIndex x) m.electrons) :
    let ν := nuclearClusterLabel x
    (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (q.val d)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons →
    ∀ (a b : NuclearClusterIndex x),
      q.val a < (nuclearFragment m ν a).electrons →
      (nuclearFragment m ν b).electrons < q.val b →
      x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
        groundEnergy m Y.val < fragmentThreshold (nuclearFragment m ν) Q m.electrons}) := by
  intro ν hOpt a b ha hb
  classical
  have hab : a ≠ b := by
    intro h
    subst b
    exact (lt_asymm ha) hb
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  apply multiClusterBoundary_mem_strictClosure_of_inducedPair_rayBinding x Q hQ a b hab q hOpt
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  let n := q.val a + q.val b
  let S : Finset (Fin n) := Finset.univ.map
    (Fin.castLEEmb (show q.val a ≤ n from Nat.le_add_right _ _))
  have hS₁ : S.card = q.val a := by simp [S]
  have hS₂ : n - S.card = q.val b := by rw [hS₁]; simp [n]
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons =
      (nuclearFragment m ν (closePairFragmentLabel a b u)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hEnergy (u : Bool) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k =
        fragmentGroundEnergy (nuclearFragment m ν (closePairFragmentLabel a b u))
          (Q (closePairFragmentLabel a b u)) k :=
    (fragmentGroundEnergy_reindex_nuclei _ _ (Z u) (Q (closePairFragmentLabel a b u)) (ρ u)
      (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  have hAttractive : (((nuclearFragment M σ false).electrons : ℝ) - S.card) *
      (((nuclearFragment M σ true).electrons : ℝ) - (n - S.card : ℕ)) < 0 := by
    rw [hS₂, hS₁, hCharge false, hCharge true]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast ha)) (sub_neg.mpr (by exact_mod_cast hb))
  have hTotal : m.electrons ≤ ∑ d, (nuclearFragment m ν d).electrons :=
    (sum_nuclearFragment_electrons m ν).symm.le
  have hBound (u : Bool) : FragmentBindingCondition (nuclearFragment M σ u) (Z u)
      (q.val (closePairFragmentLabel a b u)) := by
    intro hk
    rw [hEnergy, hEnergy]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation
      (nuclearFragment m ν) Q hTotal q hOpt (closePairFragmentLabel a b u) hk
  obtain ⟨L, hBind⟩ := exists_fragmentGroundEnergy_lt_ionicFragmentSum_on_separated_layouts
    M σ Z S hAttractive (by rw [hS₁]; exact hBound false) (by rw [hS₂]; exact hBound true)
  let e : {d : Spatial // ‖d‖ = 1} := ⟨SpatialSO3.thirdAxis.val,
    by simpa only [Metric.mem_sphere, dist_zero_right] using SpatialSO3.thirdAxis.property⟩
  refine ⟨ρ, hρ, e, max L 1, fun W c r hr hSep hY₁ hY₂ => ?_⟩
  have hrPos : 0 < r := zero_lt_one.trans_le ((le_max_right L 1).trans hr)
  have hDist : ‖c true - c false‖ = r := by
    rw [hSep, norm_smul, e.property, mul_one, Real.norm_eq_abs, abs_of_pos hrPos]
  have h := hBind W c r ((le_max_left L 1).trans hr) hDist (fun u => by
    cases u
    · exact hY₁
    · exact hY₂)
  rw [hS₂, hS₁] at h
  exact h

end Isomerization
