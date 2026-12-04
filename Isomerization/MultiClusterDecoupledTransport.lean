import Isomerization.MultiClusterRigidSectorEnergy

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

open private continuous_assignmentWeightedExpectation from Isomerization.MultiClusterRigidSectorEnergy in
open private rigidOccupationCoreToClosed rigidOccupationCoreToClosed_denseRange
  from Isomerization.MultiClusterRigidSectorTransport in
set_option maxHeartbeats 4500000 in
/-- The actual closed cross diagonal is the weighted integral on one
assignment cell multiplied by the number of equivalent assignments. -/
theorem closedOccupationCrossPair_diag_eq_weightedRepresentative
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hSep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    (closedOccupationCrossPair m Y ν hd c q hSep hY u.val u.val).re =
      (occupationAssignmentCellCount q : ℝ) *
        ∑ s : Spins n, ∫ x, clusterSectorCrossPotential m Y ν R c q x *
          ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) s x‖ ^ 2 := by
  let V := clusterSectorCrossPotential m Y ν R c q
  let B := closedOccupationCrossPair m Y ν hd c q hSep hY
  have hMeas := clusterSectorCrossPotential_measurable m Y ν R c q
  have hBound := clusterSectorCrossPotential_abs_le m Y ν hd c q hSep hY
  have hDis := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by
    linarith only [hR, hFour hab]
  have hCont := continuous_assignmentWeightedExpectation R c σ V hMeas hBound
  have hB : Continuous (fun w : sobolevGraphClosure n => (B w w).re) :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  refine (rigidOccupationCoreToClosed_denseRange (R := R) q c).induction_on u
    (isClosed_eq (hB.comp continuous_subtype_val) (continuous_const.mul (hCont.comp continuous_subtype_val))) ?_
  intro ψ
  let ζ := occupationAssignmentComponent R c σ ψ.val.val
  let hζ := occupationAssignmentComponent_smooth_compact R c σ ψ.val
  change (B (formCoreToClosure n ψ.val) (formCoreToClosure n ψ.val)).re =
    (occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∫ x, V x *
      ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n (formCoreToClosure n ψ.val)) s x‖ ^ 2
  rw [closedOccupationCrossPair_core_diag,
    occupationAssignmentPhysicalComponent_core hR hFour q ψ.val ψ.property σ]
  have hEq (s : Spins n) :
      (∫ x, V x * ‖smoothSpinorAmbientL2 ζ hζ s x‖ ^ (2 : ℕ)) = ∫ x, V x * ‖ζ s x‖ ^ (2 : ℕ) := by
    apply integral_congr_ae
    filter_upwards [smoothSpinorAmbientL2_ae ζ hζ s] with x hx
    rw [hx]
  refine (occupationAssignmentComponent_weightedPotential_eq V hMeas hBound
    (clusterSectorCrossPotential_perm m Y ν R c q hDis) hR hFour q ψ.val ψ.property σ hσ).trans ?_
  apply congrArg ((occupationAssignmentCellCount q : ℝ) * ·)
  exact Finset.sum_congr rfl fun s _ => (hEq s).symm

set_option maxHeartbeats 5500000 in
/-- Rigid translation of each fragment and its assigned electrons leaves
the total closed form with its exact cross term subtracted invariant. -/
theorem rigidOccupationClosedTransport_decoupled_diag_eq
    {R d₀ d₁ : ℝ} (hR : 0 < R) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    {c c' : ι → Spatial}
    (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (hs₀ : Pairwise fun a b => 2 * R + d₀ ≤ dist (c a) (c b))
    (hs₁ : Pairwise fun a b => 2 * R + d₁ ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (m : Molecule) (ν : Fin m.nuclei → ι) (Y W : Configuration m)
    (hShape : ∀ a, nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (c' a - c a) (nuclearFragmentConfiguration m Y ν a))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (hW : ∀ j, dist (W.val j) (c' (ν j)) ≤ R)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let v := (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val
    (closedOccupationDecoupledPair m W ν hd₁ c' q hs₁ hW (nuclearRepulsion m W - 1) v v).re =
      (closedOccupationDecoupledPair m Y ν hd₀ c q hs₀ hY (nuclearRepulsion m Y - 1) u.val u.val).re := by
  intro v
  let T := rigidOccupationClosedTransport hR hc hc' q σ hσ
  let N : ℝ := occupationAssignmentCellCount q
  let d := assignmentCentreDisplacement σ c c'
  let A := occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val)
  let V₀ := clusterSectorCrossPotential m Y ν R c q
  let V₁ := clusterSectorCrossPotential m W ν R c' q
  let B₀ := closedOccupationCrossPair m Y ν hd₀ c q hs₀ hY
  let B₁ := closedOccupationCrossPair m W ν hd₁ c' q hs₁ hW
  have hCross₀ := closedOccupationCrossPair_diag_eq_weightedRepresentative m Y ν hR hd₀ c q hc hs₀ hY σ hσ u
  have hCross₁ := closedOccupationCrossPair_diag_eq_weightedRepresentative
    m W ν hR hd₁ c' q hc' hs₁ hW σ hσ (T u)
  have hShift := rigidOccupationClosedTransport_weightedRepresentative hR hc hc' q σ hσ u V₁
  change (B₀ u.val u.val).re = N * ∑ s, ∫ x, V₀ x * ‖A s x‖ ^ (2 : ℕ) at hCross₀
  change (B₁ v v).re = N * ∑ s, ∫ x, V₁ x *
    ‖occupationAssignmentPhysicalComponent R c' σ (formEmbedding n v) s x‖ ^ (2 : ℕ) at hCross₁
  rw [hShift] at hCross₁
  have hE := rigidOccupationClosedTransport_energy_sub_eq_crossExpectation hR hc hc' q σ hσ
    m ν Y W hShape hY hW u
  change closedFragmentEnergyForm m W n v - closedFragmentEnergyForm m Y n u.val =
    N * ∑ s, ∫ x, (V₁ (x + d) - V₀ x) * ‖A s x‖ ^ (2 : ℕ) at hE
  have hInt (V : Positions n → ℝ) (hV : Measurable V) {C : ℝ}
      (hC : ∀ x, |V x| ≤ C) (s : Spins n) :
      Integrable (fun x => V x * ‖A s x‖ ^ (2 : ℕ)) := by
    refine ((spinorL2_integrable_norm_sq (A s)).const_mul C).mono'
      (hV.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (A s)).norm.pow 2)) (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖A s x‖)]
    exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)
  have hSplit (s : Spins n) : (∫ x, (V₁ (x + d) - V₀ x) * ‖A s x‖ ^ (2 : ℕ)) =
      (∫ x, V₁ (x + d) * ‖A s x‖ ^ (2 : ℕ)) - ∫ x, V₀ x * ‖A s x‖ ^ (2 : ℕ) := by
    simp only [sub_mul]
    exact integral_sub
      (hInt (fun x => V₁ (x + d)) ((clusterSectorCrossPotential_measurable m W ν R c' q).comp
        (measurable_id.add measurable_const)) (fun x => clusterSectorCrossPotential_abs_le m W ν hd₁ c' q hs₁ hW (x + d)) s)
      (hInt V₀ (clusterSectorCrossPotential_measurable m Y ν R c q)
        (clusterSectorCrossPotential_abs_le m Y ν hd₀ c q hs₀ hY) s)
  simp_rw [hSplit, Finset.sum_sub_distrib, mul_sub] at hE
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
  change closedFragmentEnergyForm m W n v - (B₁ v v).re =
    closedFragmentEnergyForm m Y n u.val - (B₀ u.val u.val).re
  linarith only [hE, hCross₀, hCross₁]

end Isomerization
