import Isomerization.ClusterDirichletDomain
import Isomerization.CoulombGroundState

open MeasureTheory Set Metric Filter
open scoped Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- Bounded sequences in the Dirichlet form domain of a bounded set are
totally bounded in the physical L² space. -/
theorem totallyBounded_range_formEmbedding_of_bounded_dirichlet (A : Set (Positions n))
    (hA : Bornology.IsBounded A) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ j, u j ∈ closedDirichletFormDomain A) {R : ℝ} (hRu : ∀ j, ‖u j‖ ≤ R) :
    TotallyBounded (range fun j => formEmbedding n (u j)) := by
  let F := formEmbedding n
  have hR : 0 ≤ R := (norm_nonneg (u 0)).trans (hRu 0)
  apply totallyBounded_of_uniform_approximation
  intro ε hε
  let δ := min 1 (ε / (‖F‖ + 1))
  have hOp : 0 < ‖F‖ + 1 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hOp)
  have hexist (j : ℕ) : ∃ ψ : FermionFormCore n,
      (∀ s x, ψ.val s x ≠ 0 → x ∈ A) ∧ dist (u j) (formCoreToClosure n ψ) < δ := by
    have hmem : u j ∈ closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) := by
      rw [← closedDirichletFormDomain_carrier]
      exact hu j
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hclose⟩ := Metric.mem_closure_iff.mp hmem δ hδ
    exact ⟨ψ, hψ, hclose⟩
  choose ψ hψ hdist using hexist
  have hGraph (j : ℕ) : ‖formCoreGraph n (ψ j)‖ ≤ R + 1 := by
    change ‖formCoreToClosure n (ψ j)‖ ≤ _
    have hsum : formCoreToClosure n (ψ j) = (formCoreToClosure n (ψ j) - u j) + u j :=
      (sub_add_cancel _ _).symm
    calc
      _ = ‖(formCoreToClosure n (ψ j) - u j) + u j‖ :=
        congrArg (fun v : sobolevGraphClosure n => ‖v‖) hsum
      _ ≤ ‖formCoreToClosure n (ψ j) - u j‖ + ‖u j‖ := norm_add_le _ _
      _ ≤ _ := by
        have hD : ‖formCoreToClosure n (ψ j) - u j‖ ≤ 1 := by
          rw [← dist_eq_norm, dist_comm]
          exact (hdist j).le.trans (min_le_left _ _)
        linarith only [hD, hRu j]
  have hGraphSq (j : ℕ) : mass (ψ j).val + kineticEnergy (ψ j).val ≤ (R + 1) ^ 2 := by
    rw [← formCoreGraph_norm_sq (ψ j)]
    exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hR zero_le_one)).mpr (hGraph j)
  have hMass (j : ℕ) : mass (ψ j).val ≤ (R + 1) ^ 2 :=
    (le_add_of_nonneg_right (kineticEnergy_nonneg (ψ j).val)).trans (hGraphSq j)
  have hKinetic (j : ℕ) : kineticEnergy (ψ j).val ≤ (R + 1) ^ 2 := by
    have hm : 0 ≤ mass (ψ j).val := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_left hm).trans (hGraphSq j)
  have hTight : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) r)ᶜ, ‖(ψ j).val s x‖ ^ 2) ≤ η := by
    intro η hη
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : Positions n)).mp hA
    let r' := max r 1
    have hsub : A ⊆ ball (0 : Positions n) r' := hr.trans (ball_subset_ball (le_max_left _ _))
    refine ⟨r', zero_lt_one.trans_le (le_max_right _ _), .of_forall fun j => ?_⟩
    exact by
      have hzero (s : Spins n) : (∫ x in (ball (0 : Positions n) r')ᶜ, ‖(ψ j).val s x‖ ^ 2) = 0 := by
        calc
          _ = ∫ x in (ball (0 : Positions n) r')ᶜ, (0 : ℝ) := by
            apply setIntegral_congr_fun measurableSet_ball.compl
            intro x hx
            have hz : (ψ j).val s x = 0 := by
              by_contra hne
              exact hx (hsub (hψ j s x hne))
            simp [hz]
          _ = _ := by simp
      simp only [hzero, Finset.sum_const_zero]
      exact hη.le
  let S := range fun j => fermionCoreToL2 n (ψ j)
  have hS : TotallyBounded S :=
    totallyBounded_fermionCoreToL2_of_mass_kinetic_tight ψ (by positivity) (sq_nonneg _) hMass hKinetic hTight
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨fermionCoreToL2 n (ψ j), mem_range_self j, ?_⟩
  rw [← formEmbedding_core]
  change dist (F (u j)) (F (formCoreToClosure n (ψ j))) < ε
  calc
    _ = ‖F (u j - formCoreToClosure n (ψ j))‖ := by rw [dist_eq_norm, map_sub]
    _ ≤ ‖F‖ * dist (u j) (formCoreToClosure n (ψ j)) := by
      rw [dist_eq_norm]
      exact F.le_opNorm _
    _ ≤ (‖F‖ + 1) * dist (u j) (formCoreToClosure n (ψ j)) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < (‖F‖ + 1) * δ := mul_lt_mul_of_pos_left (hdist j) hOp
    _ ≤ (‖F‖ + 1) * (ε / (‖F‖ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hOp.le
    _ = ε := by rw [mul_comm, div_mul_cancel₀ ε hOp.ne']

/-- The embedding of a bounded Dirichlet form sequence admits a strongly
convergent physical L² subsequence. -/
theorem exists_dirichlet_physical_subsequence (A : Set (Positions n))
    (hA : Bornology.IsBounded A) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ j, u j ∈ closedDirichletFormDomain A) {R : ℝ} (hRu : ∀ j, ‖u j‖ ≤ R) :
    ∃ φ : ℕ → ℕ, ∃ v : FermionHilbertL2 n, StrictMono φ ∧
      Tendsto (fun j => formEmbedding n (u (φ j))) atTop (𝓝 v) := by
  have htot := totallyBounded_range_formEmbedding_of_bounded_dirichlet A hA u hu hRu
  have hK := htot.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨v, _, φ, hφ, hv⟩ := hK.isSeqCompact (fun j => subset_closure (mem_range_self j))
  exact ⟨φ, v, hφ, hv⟩

end Isomerization
