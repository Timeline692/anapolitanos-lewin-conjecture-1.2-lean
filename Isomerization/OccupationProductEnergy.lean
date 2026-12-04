import Isomerization.OccupationRepresentativeL2
import Isomerization.PhysicalTwoFragmentProductGap
import Isomerization.ClusterOccupationForm

open MeasureTheory Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem electronicRegionIndices_bool_true_eq_compl (σ : Fin n → Bool) :
    electronicRegionIndices (some ∘ σ) true = (electronicRegionIndices (some ∘ σ) false)ᶜ := by
  ext i
  simp only [Finset.mem_compl, mem_electronicRegionIndices, Function.comp_apply, Option.some.injEq]
  cases σ i <;> simp

/-- The allocation threshold agrees with the two isolated energies in the
ordering of the representative product space. -/
theorem clusterOccupationThreshold_bool_eq_twoFragmentEnergy (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q) :
    let S := electronicRegionIndices (some ∘ σ) false
    clusterOccupationThreshold m Y ν q =
      fragmentGroundEnergy (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card +
      fragmentGroundEnergy (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card) := by
  rw [← hσ]
  simp only [clusterOccupationThreshold, Fintype.sum_bool, ← electronicRegionIndices_some_comp_card,
    electronicRegionIndices_bool_true_eq_compl, clusterComplementCard, add_comm]

/-- On a two-fragment assignment, the exact cross-subtracted energy is
the sum of the left and right restricted fragment energies. -/
theorem unnormalizedFragmentEnergyForm_sub_cross_eq_decoupledTwoFragmentEnergy
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) {R : ℝ} (hR : 0 < R)
    (c : Bool → Spatial) (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hcell : ∀ s x, ψ s x ≠ 0 → x ∈ clusterAssignmentCell R c σ) :
    unnormalizedFragmentEnergyForm m Y n ψ -
      (∑ s, ∫ x, clusterSectorCrossPotential m Y ν R c q x * ‖ψ s x‖ ^ 2) =
      decoupledTwoFragmentEnergy (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
        (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
        (electronicRegionIndices (some ∘ σ) false) ψ := by
  let V := clusterSectorCrossPotential m Y ν R c q
  let S := electronicRegionIndices (some ∘ σ) false
  let F (a : Bool) := restrictedFragmentFormDensity (nuclearFragment m ν a)
    (nuclearFragmentConfiguration m Y ν a) (electronicRegionIndices (some ∘ σ) a) ψ
  have hDisjoint := pairwise_disjoint_clusterClosedBalls R c (fun _ _ hab => by linarith only [hR, hsep hab])
  have hPoint (s : Spins n) (x : Positions n) :
      fragmentFormDensity m Y ψ s x - V x * ‖ψ s x‖ ^ 2 = F false s x + F true s x := by
    by_cases hx : ψ s x = 0
    · simp only [F, fragmentFormDensity, restrictedFragmentFormDensity, hx, norm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, sub_zero, electronicRegionIndices_bool_true_eq_compl]
      exact (Finset.sum_add_sum_compl S _).symm
    · have h := fragmentFormDensity_sub_sectorCross_eq_sum_local m Y ν R c q hDisjoint σ hσ (hcell s x hx) ψ s
      change fragmentFormDensity m Y ψ s x - V x * ‖ψ s x‖ ^ 2 = ∑ a, F a s x at h
      simpa only [Fintype.sum_bool, add_comm] using h
  have hV (s : Spins n) : Integrable (fun x => V x * ‖ψ s x‖ ^ 2) :=
    boundedPotential_mul_sq_integrable (hψ s) (clusterSectorCrossPotential_measurable m Y ν R c q)
      (clusterSectorCrossPotential_abs_le_four_radius m Y ν hR c q hsep hY)
  have hF (a : Bool) (s : Spins n) : Integrable (F a s) :=
    restrictedFragmentFormDensity_integrable _ _ _ ψ hψ s
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y ψ hψ, ← Finset.sum_sub_distrib]
  unfold decoupledTwoFragmentEnergy restrictedFragmentEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (∫ x, fragmentFormDensity m Y ψ s x) - (∫ x, V x * ‖ψ s x‖ ^ 2) =
    (∫ x, F false s x) + (∫ x, restrictedFragmentFormDensity (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) Sᶜ ψ s x)
  have heq : restrictedFragmentFormDensity (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) Sᶜ ψ s = F true s := by
    simp only [F, S, electronicRegionIndices_bool_true_eq_compl]
  rw [heq, ← integral_sub (fragmentFormDensity_integrable m Y ψ hψ s) (hV s),
    ← integral_add (hF false s) (hF true s)]
  exact integral_congr_ae (Filter.Eventually.of_forall (hPoint s))

/-- The exact decoupled energy of a smooth sector vector equals the
representative product energy multiplied by the number of assignments. -/
theorem closedOccupationDecoupledPair_core_diag_eq_assignmentEnergy (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (ψ : FermionFormCore n) (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
      (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re =
      (occupationAssignmentCellCount q : ℝ) *
        decoupledTwoFragmentEnergy (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
          (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
          (electronicRegionIndices (some ∘ σ) false) (occupationAssignmentComponent R c σ ψ.val) := by
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
  change closedFragmentEnergyForm m Y n (formCoreToClosure n ψ) - _ = _
  rw [closedFragmentEnergyForm_core, closedOccupationCrossPair_core_diag]
  have hScale := occupationAssignmentComponent_decoupledEnergy_eq m Y ν hR hFour hY q ψ hψ σ hσ
  exact hScale.trans (congrArg ((occupationAssignmentCellCount q : ℝ) * ·)
    (unnormalizedFragmentEnergyForm_sub_cross_eq_decoupledTwoFragmentEnergy m Y ν hR c hFour hY q σ hσ
      (occupationAssignmentComponent R c σ ψ.val) (occupationAssignmentComponent_smooth_compact R c σ ψ)
      (fun _ _ hx => occupationAssignmentComponent_mem_cell hR hFour q ψ.val hψ σ hx)))

end Isomerization
