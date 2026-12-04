import Isomerization.MultiClusterAssignedCrossEnergy
import Isomerization.MultiClusterMonopoleSum
import Isomerization.ClusterOccupationForm
import Isomerization.ClusterDecoupledLower

open MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The kernel error applies to the actual physical cross potential
throughout a prescribed occupation sector. -/
theorem abs_clusterSectorCrossPotential_sub_pointChargeEnergy_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hSize : 4 * R ≤ L)
    (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hSep : Pairwise fun a b => L ≤ dist (c a) (c b))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    {x : Positions n} (hx : x ∈ clusterOccupationSector R c q) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - q.val a
    |clusterSectorCrossPotential m Y ν R c q x - pointChargeEnergy Q c| ≤
      (2 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ) := by
  obtain ⟨σ, hσ, hCell⟩ := (mem_clusterOccupationSector R c q x).mp hx
  have hDis := pairwise_disjoint_clusterClosedBalls R c fun _ _ hab => by
    linarith only [hSep hab, hSize, hL]
  have hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R := by
    intro i
    cases i with
    | inl j => exact hNuc j
    | inr j => exact (hCell j).le
  intro Q
  rw [clusterSectorCrossPotential_eq_orientedFragmentSum m Y ν R c q hDis σ hσ hCell]
  simpa only [hσ, Q] using
    abs_assignedFragmentCrossCoulomb_sub_pointChargeEnergy_le m Y ν σ x c hR hL hSize hSep hSupp

set_option maxHeartbeats 4000000 in
/-- Integrating the signed kernel bound gives the monopole contribution
to the genuine physical cross-form energy on a supported core state. -/
theorem closedOccupationCrossPair_core_diag_le_pointChargeEnergy
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R L d : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hSize : 4 * R ≤ L) (hd : 0 < d)
    (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hSep : Pairwise fun a b => L ≤ dist (c a) (c b))
    (hSepForm : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (ψ : FermionFormCore n)
    (hSupp : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - q.val a
    let err := (2 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ)
    (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc
      (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re ≤
      (pointChargeEnergy Q c + err) * mass ψ.val := by
  intro Q err
  let V := clusterSectorCrossPotential m Y ν R c q
  let B := pointChargeEnergy Q c + err
  have hV (x : Positions n) (hx : x ∈ clusterOccupationSector R c q) : V x ≤ B := by
    have hErr := abs_clusterSectorCrossPotential_sub_pointChargeEnergy_le m Y ν hR hL hSize c q hSep hNuc hx
    have hE : |V x - pointChargeEnergy Q c| ≤ err := hErr
    linarith only [(abs_le.mp hE).2]
  rw [closedOccupationCrossPair_core_diag]
  change (∑ s, ∫ x, V x * ‖ψ.val s x‖ ^ (2 : ℕ)) ≤ B * ∑ s, ∫ x, ‖ψ.val s x‖ ^ (2 : ℕ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (boundedPotential_mul_sq_integrable (ψ.property.2 s)
      (clusterSectorCrossPotential_measurable m Y ν R c q)
      (clusterSectorCrossPotential_abs_le m Y ν hd c q hSepForm hNuc))
    ((continuous_compact_mass_integrable (ψ.property.2 s).1.continuous (ψ.property.2 s).2).const_mul B) ?_
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : ψ.val s x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (hV x (hSupp s x hx)) (sq_nonneg _)

/-- The integrated signed bound holds on the closed Dirichlet form domain. -/
theorem closedOccupationCrossPair_diag_le_pointChargeEnergy
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R L d : ℝ} (hR : 0 ≤ R) (hL : 0 < L) (hSize : 4 * R ≤ L) (hd : 0 < d)
    (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hSep : Pairwise fun a b => L ≤ dist (c a) (c b))
    (hSepForm : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u : sobolevGraphClosure n) (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let Q (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) - q.val a
    let err := (2 * R / L ^ (2 : ℕ)) * ((m.electrons : ℝ) + n) ^ (2 : ℕ)
    (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc u u).re ≤
      (pointChargeEnergy Q c + err) * closedMass u := by
  intro Q err
  let B := pointChargeEnergy Q c + err
  let D := {w : sobolevGraphClosure n |
    (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc w w).re ≤ B * closedMass w}
  have hContV : Continuous (fun w : sobolevGraphClosure n =>
      (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc w w).re) := by
    simp_rw [closedOccupationCrossPair_apply]
    fun_prop
  have hContM : Continuous (fun w : sobolevGraphClosure n => closedMass w) := by
    simp_rw [closedMass_eq_norm_sq_formEmbedding]
    fun_prop
  have hClosed : IsClosed D := isClosed_le hContV (continuous_const.mul hContM)
  have hCore : formCoreToClosure n '' {ψ : FermionFormCore n |
      ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q} ⊆ D := by
    rintro _ ⟨ψ, hSupp, rfl⟩
    change (closedOccupationCrossPair m Y ν hd c q hSepForm hNuc
      (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re ≤ B * closedMass (formCoreToClosure n ψ)
    rw [closedMass_core]
    exact closedOccupationCrossPair_core_diag_le_pointChargeEnergy
      m Y ν hR hL hSize hd c q hSep hSepForm hNuc ψ hSupp
  change u ∈ (closedDirichletFormDomain (clusterOccupationSector R c q) : Set _) at hu
  rw [closedDirichletFormDomain_carrier] at hu
  exact closure_minimal hCore hClosed hu

end Isomerization
