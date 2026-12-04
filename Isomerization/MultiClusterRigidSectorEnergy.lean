import Isomerization.MultiClusterRigidSectorTransport
import Isomerization.OccupationAssignmentCrossPair

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

open private ambient_weighted_diagonal_of_ae from Isomerization.OccupationAssignmentCrossPair in
omit [Fintype ι] in
private theorem continuous_assignmentWeightedExpectation (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (V : Positions n → ℝ) (hV : Measurable V) {B : ℝ} (hB : ∀ x, |V x| ≤ B) :
    Continuous (fun u : sobolevGraphClosure n =>
      ∑ s : Spins n, ∫ x, V x * ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u) s x‖ ^ 2) := by
  let A := (occupationAssignmentPhysicalComponent R c σ).comp (formEmbedding n)
  have hBound (x : Positions n) : ‖V x‖ ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  let M := ambientBoundedMultiplier V hV.aestronglyMeasurable hBound
  have hEq (u : sobolevGraphClosure n) :
      (inner ℂ (A u) (M (A u))).re =
      ∑ s : Spins n, ∫ x, V x * ‖A u s x‖ ^ 2 := by
    have h := ambient_weighted_diagonal_of_ae V (A u) (M (A u)) (fun s x => A u s x)
      (fun _ => EventuallyEq.rfl) (ambientBoundedMultiplier_ae V hV.aestronglyMeasurable hBound (A u))
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  have hCont : Continuous (fun u : sobolevGraphClosure n => (inner ℂ (A u) (M (A u))).re) :=
    Complex.continuous_re.comp (A.continuous.inner (M.continuous.comp A.continuous))
  convert hCont using 1
  funext u
  exact (hEq u).symm

open private rigidOccupationCoreToClosed rigidOccupationCoreToClosed_denseRange
  rigidOccupationCoreMap rigidOccupationClosedTransport_core rigidOccupationCoreMap_component
  from Isomerization.MultiClusterRigidSectorTransport in
set_option maxHeartbeats 3500000 in
/-- The total closed energy change equals the multiplication expectation of
the pulled-back change in the Coulomb potential on the representative cell. -/
theorem rigidOccupationClosedTransport_energy_sub_of_boundedChange
    {R : ℝ} (hR : 0 < R) {c c' : ι → Spatial}
    (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (m : Molecule) (Y W : Configuration m)
    (V : Positions n → ℝ) (hV : Measurable V) {B : ℝ} (hB : ∀ x, |V x| ≤ B)
    (hChange : ∀ x ∈ clusterAssignmentCell R c σ,
      (nuclearRepulsion m W + fragmentElectronicPotential m W (x + assignmentCentreDisplacement σ c c')) -
        (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) = V x)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    closedFragmentEnergyForm m W n (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val -
        closedFragmentEnergyForm m Y n u.val =
      (occupationAssignmentCellCount q : ℝ) *
        ∑ s : Spins n, ∫ x, V x * ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) s x‖ ^ 2 := by
  let T := rigidOccupationClosedTransport hR hc hc' q σ hσ
  let N : ℝ := occupationAssignmentCellCount q
  let d := assignmentCentreDisplacement σ c c'
  have hCont := continuous_assignmentWeightedExpectation R c σ V hV hB
  refine (rigidOccupationCoreToClosed_denseRange (R := R) q c).induction_on u
    (isClosed_eq (((continuous_closedFragmentEnergyForm m W n).comp
      (continuous_subtype_val.comp T.continuous)).sub
        ((continuous_closedFragmentEnergyForm m Y n).comp continuous_subtype_val))
      (continuous_const.mul (hCont.comp continuous_subtype_val))) ?_
  intro ψ
  let φ := rigidOccupationCoreMap hR hc hc' q σ hσ ψ
  have hT : T (rigidOccupationCoreToClosed q c ψ) = rigidOccupationCoreToClosed q c' φ :=
    rigidOccupationClosedTransport_core hR hc hc' q σ hσ ψ
  change closedFragmentEnergyForm m W n (T (rigidOccupationCoreToClosed q c ψ)).val -
      closedFragmentEnergyForm m Y n (formCoreToClosure n ψ.val) =
    N * ∑ s, ∫ x, V x * ‖occupationAssignmentPhysicalComponent R c σ
      (formEmbedding n (formCoreToClosure n ψ.val)) s x‖ ^ 2
  rw [hT]
  change closedFragmentEnergyForm m W n (formCoreToClosure n φ.val) -
      closedFragmentEnergyForm m Y n (formCoreToClosure n ψ.val) = _
  rw [closedFragmentEnergyForm_core, closedFragmentEnergyForm_core,
    occupationAssignmentComponent_energy_eq m W hR hc' q φ.val φ.property σ hσ,
    occupationAssignmentComponent_energy_eq m Y hR hc q ψ.val ψ.property σ hσ,
    occupationAssignmentPhysicalComponent_core hR hc q ψ.val ψ.property σ, ← mul_sub]
  apply congrArg (N * ·)
  let v := occupationAssignmentComponent R c σ ψ.val.val
  let w := occupationAssignmentComponent R c' σ φ.val.val
  have hv := occupationAssignmentComponent_smooth_compact R c σ ψ.val
  have hw := occupationAssignmentComponent_smooth_compact R c' σ φ.val
  have hwv : w = fun s x => v s (x - d) := rigidOccupationCoreMap_component hR hc hc' q σ hσ ψ
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m W w hw,
    unnormalizedFragmentEnergyForm_eq_integral_density m Y v hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hInt : Integrable (fun x => fragmentFormDensity m W w s (x + d)) :=
    (measurePreserving_add_right (volume : Measure (Positions n)) d).integrable_comp_of_integrable
      (fragmentFormDensity_integrable m W w hw s)
  rw [← integral_add_right_eq_self (fragmentFormDensity m W w s) d,
    ← integral_sub hInt (fragmentFormDensity_integrable m Y v hv s)]
  refine integral_congr_ae ?_
  filter_upwards [smoothSpinorAmbientL2_ae v hv s] with x hx
  rw [hx]
  simp only [fragmentFormDensity, hwv, sub_eq_add_neg, fderiv_comp_add_right, add_neg_cancel_right]
  by_cases hz : v s x = 0
  · simp [hz]
  have hvCell : x ∈ clusterAssignmentCell R c σ :=
    occupationAssignmentComponent_mem_cell hR hc q ψ.val.val ψ.property σ hz
  rw [← hChange x hvCell]
  ring

open private restrictedElectronicPotential_translate nuclearRepulsion_translate_product
  from Isomerization.DecoupledDipoleTranslation in
/-- With each nuclear fragment translated by its centre displacement, the
only change in the physical Coulomb potential is the cross-cluster part. -/
theorem rigidOccupation_fragmentPotential_sub_eq_cross
    {R : ℝ} (hR : 0 < R) {c c' : ι → Spatial}
    (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (m : Molecule) (ν : Fin m.nuclei → ι) (Y W : Configuration m)
    (hShape : ∀ a, nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (c' a - c a) (nuclearFragmentConfiguration m Y ν a))
    {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) :
    let x' := x + assignmentCentreDisplacement σ c c'
    (nuclearRepulsion m W + fragmentElectronicPotential m W x') -
      (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) =
      clusterSectorCrossPotential m W ν R c' q x' - clusterSectorCrossPotential m Y ν R c q x := by
  intro x'
  have hx' : x' ∈ clusterAssignmentCell R c' σ :=
    (mem_clusterAssignmentCell_sub_displacement R c c' σ x').mp (by
      change x + assignmentCentreDisplacement σ c c' - assignmentCentreDisplacement σ c c' ∈ _
      rwa [add_sub_cancel_right])
  have hs := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by
    linarith only [hc hab, hR]
  have hs' := pairwise_disjoint_clusterClosedBalls R c' fun a b hab => by
    linarith only [hc' hab, hR]
  rw [fragmentPotential_eq_sum_assigned_add_sector_cross m W ν R c' q hs' σ hσ hx',
    fragmentPotential_eq_sum_assigned_add_sector_cross m Y ν R c q hs σ hσ hx]
  have hSame (a : ι) :
      nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m W ν a) +
        restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m W ν a)
          (electronicRegionIndices (some ∘ σ) a) x' =
      nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) +
        restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
          (electronicRegionIndices (some ∘ σ) a) x := by
    rw [hShape a, nuclearRepulsion_translate_product]
    rw [restrictedElectronicPotential_translate _ _ _ _ (assignmentCentreDisplacement σ c c') x'
      (fun i hi => by
        have hσi : σ i = a := by simpa using hi
        simp only [assignmentCentreDisplacement, hσi])]
    rw [show x' - assignmentCentreDisplacement σ c c' = x from add_sub_cancel_right _ _]
  simp only [hSame, add_sub_add_left_eq_sub]

/-- Exact total energy transport for rigid changes of centres. The
potential on the right is the genuine bounded Coulomb cross interaction
at the two configurations, in the same correlated representative. -/
theorem rigidOccupationClosedTransport_energy_sub_eq_crossExpectation
    {R : ℝ} (hR : 0 < R) {c c' : ι → Spatial}
    (hc : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hc' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (m : Molecule) (ν : Fin m.nuclei → ι) (Y W : Configuration m)
    (hShape : ∀ a, nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (c' a - c a) (nuclearFragmentConfiguration m Y ν a))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (hW : ∀ j, dist (W.val j) (c' (ν j)) ≤ R)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let d := assignmentCentreDisplacement σ c c'
    closedFragmentEnergyForm m W n (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val -
        closedFragmentEnergyForm m Y n u.val =
      (occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∫ x,
        (clusterSectorCrossPotential m W ν R c' q (x + d) -
          clusterSectorCrossPotential m Y ν R c q x) *
        ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) s x‖ ^ 2 := by
  intro d
  let V (x : Positions n) := clusterSectorCrossPotential m W ν R c' q (x + d) -
    clusterSectorCrossPotential m Y ν R c q x
  have hV : Measurable V :=
    ((clusterSectorCrossPotential_measurable m W ν R c' q).comp (measurable_id.add measurable_const)).sub
      (clusterSectorCrossPotential_measurable m Y ν R c q)
  have hB (x : Positions n) : |V x| ≤
      ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (4 * R) +
        ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (4 * R) :=
    (abs_sub _ _).trans (add_le_add
      (clusterSectorCrossPotential_abs_le_four_radius m W ν hR c' q hc' hW (x + d))
      (clusterSectorCrossPotential_abs_le_four_radius m Y ν hR c q hc hY x))
  exact rigidOccupationClosedTransport_energy_sub_of_boundedChange hR hc hc' q σ hσ
    m Y W V hV hB
    (fun x hx => rigidOccupation_fragmentPotential_sub_eq_cross hR hc hc' q σ hσ m ν Y W hShape hx)
    u

end Isomerization
