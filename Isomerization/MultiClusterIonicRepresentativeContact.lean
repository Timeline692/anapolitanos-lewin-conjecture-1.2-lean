import Isomerization.MultiClusterIonicContact
import Isomerization.MultiClusterRigidSectorTransport

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem measurable_assignedFragmentCoulombField
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (a : ι) :
    Measurable (fun x : Positions n => assignedFragmentCoulombField m Y ν σ x a) := by
  have hp (i : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y i) := by
    cases i
    · exact measurable_const
    · exact measurable_pi_apply _
  unfold assignedFragmentCoulombField assignedFragmentCrossCoulomb
  exact Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => measurable_const.mul ((hp i).dist (hp j)).inv

set_option maxHeartbeats 2500000 in
/-- The physical relative mass in one assignment gives the normalized
contact field without imposing global fermionic antisymmetry on just that
cell. In particular this covers arbitrary correlated occupation states. -/
theorem assignedFragmentCoulombField_representative_ge_monopole_sub_error
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * R ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q))
    {a b : ι} (hab : a ≠ b) {F : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F)
    (hFar : ∀ k, k ≠ a → k ≠ b → F ≤ dist (c a) (c k)) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
    let V (x : Positions n) := assignedFragmentCoulombField m Y ν σ x a
    let v := occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val)
    (Q a * Q b / dist (c a) (c b) -
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
      ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k) * closedMass u.val ≤
        (occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∫ x, V x * ‖v s x‖ ^ 2 := by
  intro Q A V v
  let D := Q a * Q b / dist (c a) (c b) -
    (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
    ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k
  let B := ∑ k ∈ Finset.univ.erase a, (2 / (4 * R)) * A a * A k
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by dsimp [A]; positivity
  have hSupp {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) :
      ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R := by
    intro i
    cases i with
    | inl i => exact hY i
    | inr i => exact (hx i).le
  have hField {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) : |V x| ≤ B := by
    unfold V assignedFragmentCoulombField
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun k hk => ?_
    have hka := (Finset.mem_erase.mp hk).1
    have h := abs_assignedFragmentCrossCoulomb_le_of_far m Y ν σ x c a k
      (by positivity : 0 < 4 * R) le_rfl (hc hka.symm) (hSupp hx)
    simpa only [hσ, A] using h
  have hLow {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) : D ≤ V x := by
    have h := assignedFragmentCoulombField_ge_monopole_sub_error m Y ν σ x c hab hF hRF
      ((show 0 < 4 * R by positivity).trans_le (hc hab)) (hc hab) hFar (hSupp hx)
    simpa only [D, V, hσ, A, Q] using h
  have hOff (s : Spins n) : ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell R c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae R c σ (formEmbedding n u.val) s).mono fun x hx hx' =>
      hx.trans (indicator_of_notMem hx' _)
  have hInt (s : Spins n) : Integrable (fun x => V x * ‖v s x‖ ^ 2) := by
    refine ((spinorL2_integrable_norm_sq (v s)).const_mul B).mono'
      ((measurable_assignedFragmentCoulombField m Y ν σ a).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (v s)).norm.pow 2)) ?_
    filter_upwards [hOff s] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell R c σ
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hField hCell) (sq_nonneg _)
    · simp [hx hCell]
  have hMass := closedOccupationAssignment_mass_factor hR hc q σ hσ u.property
  change (occupationAssignmentCellCount q : ℝ) * ‖v‖ ^ 2 = _ at hMass
  rw [PiLp.norm_sq_eq_of_L2] at hMass
  simp_rw [spinorL2_norm_sq_eq_integral] at hMass
  rw [← hMass, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((spinorL2_integrable_norm_sq (v s)).const_mul D) (hInt s) ?_
  filter_upwards [hOff s] with x hx
  by_cases hCell : x ∈ clusterAssignmentCell R c σ
  · exact mul_le_mul_of_nonneg_right (hLow hCell) (sq_nonneg _)
  · simp [hx hCell]

end Isomerization
