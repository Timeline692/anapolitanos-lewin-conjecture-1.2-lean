import Isomerization.FragmentCutoffGraphApproximation
import Isomerization.PhysicalFragmentProductGap

open Set
open scoped InnerProductSpace ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem singleClusterInteriorMultiplier_mem_closedBallFormDomain (c : Spatial) {R : ℝ}
    (hR : 0 < R) (hLarge : 1 + Real.log ((n : ℝ) + 1) ≤ R) (u : sobolevGraphClosure n) :
    clusterInteriorMultiplier (fun _ : Unit => c) hR u ∈
      closedDirichletFormDomain (Metric.ball (fun _ : Fin n => c) (4 * R)) := by
  have hI : multiClusterInteriorRegion (n := n) (4 * R) (fun _ : Unit => c) =
      Metric.ball (fun _ : Fin n => c) (4 * R) := by
    ext x
    rw [mem_multiClusterInteriorRegion, Metric.mem_ball, dist_pi_lt_iff (by positivity : 0 < 4 * R)]
    exact ⟨fun h i => (h i).choose_spec, fun h i => ⟨(), h i⟩⟩
  rw [← hI]
  apply clusterInteriorMultiplier_mem_closedDirichletFormDomain (fun _ : Unit => c) hR _ u
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, add_zero]
  exact mul_le_mul_of_nonneg_left hLarge (by norm_num)

/-- The fixed-fragment exponential tail estimate in a ball about any fixed
center, obtained by taking just one cluster in the exterior estimate. -/
theorem exists_singleClusterGround_exponential_tail_of_le_charge (m : Molecule) (Y : Configuration m)
    (c : Spatial) (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (u : sobolevGraphClosure n),
      IsClosedFragmentGroundMinimizer m Y n u → ∀ R : ℝ,
      closedMassOn (multiClusterExteriorRegion (R / 2) (fun _ : Unit => c)) u ≤
        Real.exp (-2 * a * R) * M := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let Q : ∀ a : Unit, Configuration (nuclearFragment m ν a) :=
    fun a => translate (nuclearFragment m ν a) (-c) (nuclearFragmentConfiguration m Y ν a)
  obtain ⟨a, L, M, ha, _hL, hM, hTail⟩ := uniform_ground_exponential_exterior_tail_on_compact
    m ν hn hnZ (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  have hTrans (j : Unit) : nuclearFragmentConfiguration m Y ν j =
      translate (nuclearFragment m ν j) c (Q j) := by
    simpa only [Q, neg_neg] using
      (translate_neg_translate (nuclearFragment m ν j) (-c) (nuclearFragmentConfiguration m Y ν j)).symm
  have hSep : Pairwise fun j k : Unit => L ≤ dist c c := fun j k h => (h (Subsingleton.elim j k)).elim
  refine ⟨a, M, ha, hM, fun u hu R => ?_⟩
  apply closedMassOn_le_of_jetLIntegral_le _ u (mul_nonneg (Real.exp_nonneg _) hM)
  have H := hTail Q (mem_singleton Q) Y (fun _ : Unit => c) hTrans hSep u hu (R / 2)
  simpa only [show -4 * a * (R / 2) = -2 * a * R by ring] using H

/-- The graph-domain lift of an actual physical isolated ground basis vector. -/
def coulombGroundBasisFormOfBinding (m : Molecule) (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) : sobolevGraphClosure n :=
  coulombGroundProjectionLiftOfBinding m Y hb (coulombGroundBasisVectorOfBinding m Y hb i)

theorem formEmbedding_coulombGroundBasisFormOfBinding (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) :
    formEmbedding n (coulombGroundBasisFormOfBinding m Y hb i) = coulombGroundBasisVectorOfBinding m Y hb i := by
  unfold coulombGroundBasisFormOfBinding
  rw [formEmbedding_coulombGroundProjectionLiftOfBinding]
  letI := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y hb
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection_eq_self_iff.mpr
    ((coulombGroundOrthonormalBasisOfBinding m Y hb i).property)

theorem isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding (m : Molecule)
    (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) :
    IsClosedFragmentGroundMinimizer m Y n (coulombGroundBasisFormOfBinding m Y hb i) := by
  refine isClosedFragmentGroundMinimizer_of_mem_groundSpace
    (coulombGroundProjectionLiftOfBinding_mem m Y hb _) ?_
  rw [formEmbedding_coulombGroundBasisFormOfBinding]
  exact (coulombGroundBasisVectorOfBinding_orthonormal m Y hb).norm_eq_one i

set_option maxHeartbeats 1800000 in
/-- All cutoff basis vectors lie in the same ball form domain and satisfy
simultaneous bounds in the physical norm, excess energy and graph norm. -/
theorem exists_coulombGroundBasis_cutoff_on_ball_of_le_charge (m : Molecule) (Y : Configuration m)
    (c : Spatial) (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M C : ℝ, 0 < a ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∀ {R : ℝ} (hR : 0 < R), 1 + Real.log ((n : ℝ) + 1) ≤ R →
      ∀ i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n)),
        let b := coulombGroundBasisFormOfBinding m Y (fragmentBindingCondition_of_le_charge m Y hnZ) i
        let v := clusterInteriorMultiplier (fun _ : Unit => c) hR b
        let T := Real.exp (-2 * a * R) * M
        let β := max (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0
        v ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin n => c) (4 * R)) ∧
          ‖coulombGroundBasisJointOfBinding m Y (fragmentBindingCondition_of_le_charge m Y hnZ) i -
            spinorAmbientL2ToL2 n (formEmbedding n v).val‖ ≤ Real.sqrt T ∧
          (closedFragmentGroundExcessPair m Y n v v).re ≤ (C / R ^ 2) * T ∧
          ‖v - b‖ ^ 2 ≤ 2 * (C / R ^ 2 + β) * T := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_singleClusterGround_exponential_tail_of_le_charge m Y c hn hnZ
  obtain ⟨C, hC, hApprox⟩ := clusterInteriorMultiplier_ground_approximation n
  refine ⟨a, M, C, ha, hM, hC, fun {R} hR hLarge i => ?_⟩
  let hb := fragmentBindingCondition_of_le_charge m Y hnZ
  let b := coulombGroundBasisFormOfBinding m Y hb i
  let v := clusterInteriorMultiplier (fun _ : Unit => c) hR b
  let T := Real.exp (-2 * a * R) * M
  let β := max (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0
  have hbG := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m Y hb i
  obtain ⟨hL2, hEnergy, hGraph⟩ := hApprox m Y (fun _ : Unit => c) hR b hbG
  have hT := hTail b hbG R
  refine ⟨singleClusterInteriorMultiplier_mem_closedBallFormDomain c hR hLarge b, ?_, ?_, ?_⟩
  · change ‖coulombGroundBasisJointOfBinding m Y hb i - spinorAmbientL2ToL2 n (formEmbedding n v).val‖ ≤ Real.sqrt T
    have hemb := formEmbedding_coulombGroundBasisFormOfBinding m Y hb i
    rw [coulombGroundBasisJointOfBinding, ← hemb, ← map_sub, LinearIsometry.norm_map]
    change ‖formEmbedding n b - formEmbedding n v‖ ≤ Real.sqrt T
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg (Real.exp_nonneg _) hM)]
    exact hL2.trans hT
  · exact hEnergy.trans (mul_le_mul_of_nonneg_left hT (div_nonneg hC (sq_nonneg R)))
  · exact hGraph.trans (mul_le_mul_of_nonneg_left hT
      (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hC (sq_nonneg R)) (le_max_right _ _))))

end Isomerization
