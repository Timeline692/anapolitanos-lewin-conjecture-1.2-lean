import Isomerization.MultiClusterChargedContactBranches
import Isomerization.MultiClusterChargedSelectedContactJoin

open Filter Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 11500000 in
/-- If no optimal allocation is neutral, all sufficiently remote strict
entrances at the fixed shapes join the same genuine molecular strict
component. This includes the charged-neutral first-contact branch. -/
theorem exists_multiCluster_fixedShape_connection_of_neutral_nonoptimal
    {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hNeutral : fragmentThreshold (nuclearFragment m ν) Q m.electrons <
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y W : Configuration m) (c d : ι → Spatial),
      (Pairwise fun i j => R ≤ dist (c i) (c j)) → (Pairwise fun i j => R ≤ dist (d i) (d j)) →
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q → (W, d) ∈ fixedShapeCentreLayouts m ν Q →
      groundEnergy m Y < E → groundEnergy m W < E → JoinedIn {Z | groundEnergy m Z < E} Y W := by
  intro E
  classical
  let Opt (q : ElectronAllocation ι m.electrons) : Prop :=
    (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E
  let charge (q : ElectronAllocation ι m.electrons) (j : ι) : ℝ :=
    ((nuclearFragment m ν j).electrons : ℝ) - q.val j
  have hExists : ∃ q, Opt q ∧ ∃ a b, charge q a * charge q b ≤ -1 := by
    obtain ⟨q, hq⟩ := dissociationThreshold_attained
      (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j)) m.electrons
    have hOpt : Opt q := hq
    have hNe : q ≠ neutralFragmentAllocation m ν := by
      intro h
      subst q
      exact (ne_of_gt hNeutral) hOpt
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_electronAllocation_lt_and_gt_of_ne hNe
    have hPos : 0 < charge q a := sub_pos.mpr (by exact_mod_cast ha)
    have hNeg : charge q b < 0 := sub_neg.mpr (by exact_mod_cast hb)
    exact ⟨q, hOpt, a, b, chargeProduct_le_neg_one_of_neg (mul_neg_of_pos_of_neg hPos hNeg)⟩
  obtain ⟨G, L, hG, hL, ref, hRef⟩ := exists_common_strictReference_of_optimal_oppositePair_layouts m ν hn Q hExists
  obtain ⟨η, hη, hηSmall, hηCharge⟩ := exists_power_contact_radius_factor m
  obtain ⟨T, γ, hT, hγ, hContact⟩ :=
    exists_fixedShape_chargedOptimal_contact_branches m ν hν hn Q hNeutral hη hηSmall hηCharge
  obtain ⟨S, hJoinContact⟩ := exists_chargedFirstContact_join_of_reference m ν Q hG hγ ref hRef
  have hPowLimit : Filter.Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hPowLimit.eventually (eventually_ge_atTop S))
  let R := max T B
  have hR : 1 ≤ R := hT.trans (le_max_left _ _)
  have hJoinOne (Y : Configuration m) (c : ι → Spatial)
      (hC : Pairwise fun i j => R ≤ dist (c i) (c j))
      (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q) (hEnergy : groundEnergy m Y < E) :
      JoinedIn {Z | groundEnergy m Z < E} Y ref := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    let A := (Finset.univ : Finset ι).offDiag
    have hPairMem : (i, j) ∈ A := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩
    obtain ⟨p, hp, hpMin⟩ := Finset.exists_min_image A (fun k => dist (c k.1) (c k.2)) ⟨_, hPairMem⟩
    let r := dist (c p.1) (c p.2)
    have hRr : R ≤ r := hC (Finset.mem_offDiag.mp hp).2.2
    have hr : T ≤ r := (le_max_left _ _).trans hRr
    have hSep : Pairwise fun j k => r ≤ dist (c j) (c k) := fun j k hjk =>
      hpMin (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩)
    let s := r ^ (1 / 24 : ℝ)
    have hSB : S ≤ s := hB r ((le_max_right _ _).trans hRr)
    obtain ⟨hs, _, W, d, q, a, b, hW, hOpt, hab, ha, hFar, hPath, hCases⟩ :=
      hContact r hr Y c hY hSep ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, rfl⟩ E hEnergy
    exact hPath.trans (hJoinContact s hSB hs W d q a b hW hOpt hab ha hFar hCases)
  exact ⟨R, hR, fun Y W c d hc hd hY hW hEY hEW =>
    (hJoinOne Y c hc hY hEY).trans (hJoinOne W d hd hW hEW).symm⟩

end Isomerization
