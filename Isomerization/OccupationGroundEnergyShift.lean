import Isomerization.OccupationThresholdInverseComparison
import Isomerization.ClusterOccupationDecoupledGround
import Isomerization.DirichletGroundState

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

set_option maxHeartbeats 2400000 in
/-- A decoupled Dirichlet trial close to the isolated threshold controls
the shift to the true interacting occupation energy, in both directions. -/
theorem abs_closedDirichletGroundEnergy_sub_clusterOccupationThreshold_le
    {n : ℕ} (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hR : 0 < R) (hd : 0 < d)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u₀ : sobolevGraphClosure n)
    (hu₀ : u₀ ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hm₀ : closedMass u₀ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hTrial : (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY
      (clusterOccupationThreshold m Y ν q) u₀ u₀).re ≤ ε) :
    |closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) -
      clusterOccupationThreshold m Y ν q| ≤ clusterCrossNormBound m n d + ε := by
  let Ω := clusterOccupationSector R c q
  let E₀ := clusterOccupationThreshold m Y ν q
  let B := occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E₀
  let W := occupationCrossShiftOperator m Y ν hd c q hsep hY 0
  let δ := clusterCrossNormBound m n d
  have hW : ‖W‖ ≤ δ := by
    simpa only [abs_zero, add_zero, W, δ] using
      (norm_occupationCrossShiftOperator_le m Y ν hd c q hsep hY (0 : ℝ))
  have hDiff (u : sobolevGraphClosure n) (hm : closedMass u = 1) :
      |closedFragmentEnergyForm m Y n u - E₀ - (B u u).re| ≤ δ := by
    have he := congrArg Complex.re
      (occupationInteracting_sub_decoupledAtEnergy_apply m Y ν hd c q hsep hY E₀ 0 u u)
    simp only [Complex.sub_re, add_zero, occupationInteractingAtEnergyPair_diag_re m Y E₀ u, hm, mul_one] at he
    change closedFragmentEnergyForm m Y n u - E₀ - (B u u).re =
      (inner ℂ (formEmbedding n u) (W (formEmbedding n u))).re at he
    have hPhys : ‖formEmbedding n u‖ = 1 := by
      rw [closedMass_eq_norm_sq_formEmbedding] at hm
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hm)
    rw [he]
    calc
      _ ≤ ‖inner ℂ (formEmbedding n u) (W (formEmbedding n u))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖formEmbedding n u‖ * ‖W (formEmbedding n u)‖ := norm_inner_le_norm _ _
      _ ≤ ‖formEmbedding n u‖ * (‖W‖ * ‖formEmbedding n u‖) :=
        mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)
      _ ≤ δ := by rw [hPhys, mul_one, one_mul]; exact hW
  have hLower (u : sobolevGraphClosure n) (hu : u ∈ closedDirichletFormDomain Ω) :
      0 ≤ (B u u).re := by
    change 0 ≤ (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E₀ u u).re
    rw [occupationDecoupledAtEnergyPair_diag_re, sub_nonneg]
    exact closedOccupationDecoupledPair_diag_ge_threshold m Y ν hR hd c q hsep hFour hY hu
  have hmem : closedFragmentEnergyForm m Y n u₀ ∈ dirichletTrialEnergies m Y Ω :=
    ⟨u₀, ⟨hu₀, hm₀⟩, rfl⟩
  have hlo : E₀ - δ ≤ closedDirichletGroundEnergy m Y Ω := by
    apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨u, ⟨hu, hm⟩, rfl⟩
    linarith only [(abs_le.mp (hDiff u hm)).1, hLower u hu]
  have hhi : closedDirichletGroundEnergy m Y Ω ≤ closedFragmentEnergyForm m Y n u₀ :=
    csInf_le ⟨fragmentGroundEnergy m Y n, fun _ =>
      fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩ hmem
  change |closedDirichletGroundEnergy m Y Ω - E₀| ≤ δ + ε
  change (B u₀ u₀).re ≤ ε at hTrial
  exact abs_le.mpr ⟨by linarith only [hlo, hε],
    by linarith only [hhi, hTrial, (abs_le.mp (hDiff u₀ hm₀)).2]⟩


/-- When geometric separation is comparable to r, a decoupled trial
with O(r⁻¹) excess provides the shift used in the Schur inverse estimates. -/
theorem abs_closedDirichletGroundEnergy_sub_clusterOccupationThreshold_le_inv_distance
    {n : ℕ} (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d r : ℝ} (hR : 0 < R) (hd : 0 < d)
    (hr : 0 < r) (hrd : r ≤ 2 * d)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u₀ : sobolevGraphClosure n)
    (hu₀ : u₀ ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hm₀ : closedMass u₀ = 1) {A : ℝ} (hA : 0 ≤ A)
    (hTrial : (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY
      (clusterOccupationThreshold m Y ν q) u₀ u₀).re ≤ A / r) :
    |closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) -
      clusterOccupationThreshold m Y ν q| ≤
      (((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A) / r := by
  refine (abs_closedDirichletGroundEnergy_sub_clusterOccupationThreshold_le
      m Y ν hR hd c q hsep hFour hY u₀ hu₀ hm₀ (div_nonneg hA hr.le) hTrial).trans ?_
  rw [add_div]
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hr hrd) _

end Isomerization
