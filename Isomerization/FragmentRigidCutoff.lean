import Isomerization.FragmentBallCutoffBasis
import Isomerization.RigidShapeCompactness

open Set

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem exists_singleClusterGround_exponential_tail_on_compact (m : Molecule)
    (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (Configuration m)} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ Z ∈ K, ∀ (c : Spatial) (u : sobolevGraphClosure n),
      IsClosedFragmentGroundMinimizer m (translate m c Z) n u → ∀ R : ℝ,
      closedMassOn (multiClusterExteriorRegion (R / 2) (fun _ : Unit => c)) u ≤
        Real.exp (-2 * a * R) * M := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let Q (Z : Configuration m) (a : Unit) := nuclearFragmentConfiguration m Z ν a
  have hQ : Continuous Q := by
    apply continuous_pi
    intro a
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (nuclearFragmentEmbedding m ν a j)).comp continuous_subtype_val
  obtain ⟨a, L, M, ha, _, hM, hTail⟩ := uniform_ground_exponential_exterior_tail_on_compact
    m ν hn hnZ (hK.image hQ) (hKne.image Q)
  refine ⟨a, M, ha, hM, fun Z hZ c u hu R => ?_⟩
  apply closedMassOn_le_of_jetLIntegral_le _ u (mul_nonneg (Real.exp_nonneg _) hM)
  have hTrans (j : Unit) : nuclearFragmentConfiguration m (translate m c Z) ν j =
      translate (nuclearFragment m ν j) c (Q Z j) := rfl
  have hSep : Pairwise fun j k : Unit => L ≤ dist c c := fun j k h => (h (Subsingleton.elim j k)).elim
  have H := hTail (Q Z) (mem_image_of_mem Q hZ) (translate m c Z) (fun _ : Unit => c)
    hTrans hSep u hu (R / 2)
  simpa only [show -4 * a * (R / 2) = -2 * a * R by ring] using H

set_option maxHeartbeats 1600000 in
/-- The physical and form errors of clipping an isolated ground vector can
be taken uniform in the rigid motion of its reference shape. -/
theorem exists_coulombGround_cutoff_on_ball_rigid_uniform (m : Molecule) (Z : Configuration m)
    (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M C : ℝ, 0 < a ∧ 0 ≤ M ∧ 0 ≤ C ∧
      ∀ (Y : Configuration m) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Spatial),
      Y = translate m c (rotateConfiguration m U Z) →
      ∀ {R : ℝ} (hR : 0 < R), 1 + Real.log ((n : ℝ) + 1) ≤ R →
      ∀ u : sobolevGraphClosure n, IsClosedFragmentGroundMinimizer m Y n u →
        let v := clusterInteriorMultiplier (fun _ : Unit => c) hR u
        let T := Real.exp (-2 * a * R) * M
        let β := max (fragmentGroundEnergy m Z n + (coulombFormShift m n + 1)) 0
        v ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin n => c) (4 * R)) ∧
          ‖formEmbedding n u - formEmbedding n v‖ ^ 2 ≤ T ∧
          (closedFragmentGroundExcessPair m Y n v v).re ≤ (C / R ^ 2) * T ∧
          ‖v - u‖ ^ 2 ≤ 2 * (C / R ^ 2 + β) * T := by
  obtain ⟨K, hK, hZ, hRot⟩ := exists_compact_rigidShapeFamily m Z
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_singleClusterGround_exponential_tail_on_compact m hn hnZ hK ⟨Z, hZ⟩
  obtain ⟨C, hC, hApprox⟩ := clusterInteriorMultiplier_ground_approximation n
  refine ⟨a, M, C, ha, hM, hC, fun Y U c hY {R} hR hLarge u hu => ?_⟩
  have hT := hTail (rotateConfiguration m U Z) (hRot U) c u (hY ▸ hu) R
  obtain ⟨hPhys, hEnergy, hGraph⟩ := hApprox m Y (fun _ : Unit => c) hR u hu
  refine ⟨singleClusterInteriorMultiplier_mem_closedBallFormDomain c hR hLarge u, hPhys.trans hT,
    hEnergy.trans (mul_le_mul_of_nonneg_left hT (div_nonneg hC (sq_nonneg R))), ?_⟩
  have hβ : fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n ≤
      fragmentGroundEnergy m Z n + (coulombFormShift m n + 1) := by
    have hE : fragmentGroundEnergy m Y n = fragmentGroundEnergy m Z n := by
      rw [hY, fragmentGroundEnergy_translate, fragmentGroundEnergy_rotate]
    unfold nuclearEnergyShift
    linarith only [hE, nuclearRepulsion_nonneg m Y]
  exact hGraph.trans ((mul_le_mul_of_nonneg_left hT
    (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hC (sq_nonneg R)) (le_max_right _ _)))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (max_le_max_right 0 hβ) _) (by norm_num))
      (mul_nonneg (Real.exp_nonneg _) hM)))

end Isomerization
