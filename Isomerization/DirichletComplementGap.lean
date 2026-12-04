import Isomerization.CoulombGroundProjection

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- A normalized vector in the graph-domain ground space is a closed-form
ground minimizer. -/
theorem isClosedFragmentGroundMinimizer_of_mem_groundSpace {m : Molecule} {Y : Configuration m}
    {u : sobolevGraphClosure n} (hu : u ∈ closedFragmentGroundSpace m Y n)
    (hnorm : ‖formEmbedding n u‖ = 1) :
    IsClosedFragmentGroundMinimizer m Y n u := by
  refine ⟨hnorm, ?_⟩
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hnorm, one_pow]
  have hzero := congrArg Complex.re (closedFragmentGroundExcessPair_apply_ground m Y n u u hu)
  rw [closedFragmentGroundExcessPair_diag_re, hm, mul_one, Complex.zero_re,
    closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Y n (coulombFormShift m n) u hm] at hzero
  exact sub_eq_zero.mp hzero

set_option maxHeartbeats 1000000 in
/-- Orthogonality to the cut-off ground states bounds the full ground
projection by the squared physical error of the cutoff on normalized ground vectors. -/
theorem coulombGroundProjection_norm_sq_le_of_orthogonal_cutoff (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) (F : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hcut : ∀ u, IsClosedFragmentGroundMinimizer m Y n u →
      ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 ≤ δ)
    (f : FermionHilbertL2 n)
    (horth : ∀ u, IsClosedFragmentGroundMinimizer m Y n u → inner ℂ (formEmbedding n (F u)) f = 0) :
    ‖coulombGroundProjection m Y hnZ f‖ ^ 2 ≤ δ * ‖f‖ ^ 2 := by
  let p := coulombGroundProjection m Y hnZ f
  change ‖p‖ ^ 2 ≤ _
  by_cases hp₀ : p = 0
  · simpa only [hp₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      mul_nonneg hδ (sq_nonneg ‖f‖)
  let r := ‖p‖
  have hr : 0 < r := norm_pos_iff.mpr hp₀
  let w := coulombGroundProjectionLift m Y hnZ f
  have hw : formEmbedding n w = p := formEmbedding_coulombGroundProjectionLift m Y hnZ f
  let u := ((r⁻¹ : ℝ) : ℂ) • w
  have hUw : u ∈ closedFragmentGroundSpace m Y n :=
    (closedFragmentGroundSpace m Y n).smul_mem _ (coulombGroundProjectionLift_mem m Y hnZ f)
  have hU : formEmbedding n u = ((r⁻¹ : ℝ) : ℂ) • p := by
    dsimp only [u]
    rw [map_smul, hw]
  have hUnorm : ‖formEmbedding n u‖ = 1 := by
    rw [hU, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hUmin := isClosedFragmentGroundMinimizer_of_mem_groundSpace hUw hUnorm
  have hUp : p = (r : ℂ) • formEmbedding n u := by
    rw [hU, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  have hUground : formEmbedding n u ∈ coulombHamiltonianGroundEigenspace m Y n :=
    (mem_closedFragmentGroundSpace m Y n u).mp hUw
  have hperp := sub_coulombGroundProjection_mem_orthogonal m Y hnZ f (formEmbedding n u) hUground
  change inner ℂ (formEmbedding n u) (f - p) = 0 at hperp
  rw [inner_sub_right] at hperp
  have hpair : inner ℂ (formEmbedding n u) f = (r : ℂ) := by
    rw [sub_eq_zero.mp hperp, hUp, inner_smul_right, inner_self_eq_norm_sq_to_K, hUnorm]
    norm_num
  have herror : inner ℂ (formEmbedding n u - formEmbedding n (F u)) f = (r : ℂ) := by
    rw [inner_sub_left, hpair, horth u hUmin, sub_zero]
  have hB := norm_inner_le_norm (𝕜 := ℂ) (formEmbedding n u - formEmbedding n (F u)) f
  rw [herror, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le] at hB
  calc
    r ^ 2 ≤ (‖formEmbedding n u - formEmbedding n (F u)‖ * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ hr.le hB 2
    _ = ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hcut u hUmin) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
/-- A square-norm cutoff error smaller than one leaves a positive spectral
gap on the physical orthogonal complement of the cut-off ground states.
The original gap constant can be chosen independently of the cutoff. -/
theorem coulombHamiltonian_dirichletComplementGap_of_le_charge (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ (F : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n) {δ : ℝ}, δ < 1 →
      (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
        ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 ≤ δ) →
      0 < g * (1 - δ) ∧ ∀ v : sobolevGraphClosure n,
        (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
          inner ℂ (formEmbedding n (F u)) (formEmbedding n v) = 0) →
        g * (1 - δ) * closedMass v ≤
          closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundProjectionGap_of_le_charge m Y hnZ
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y hnZ)
  refine ⟨g, hg, fun F δ hδ hcut => ⟨mul_pos hg (sub_pos.mpr hδ), ?_⟩⟩
  intro v horth
  have hδ₀ : 0 ≤ δ := (sq_nonneg _).trans (hcut u hu)
  have hproj := coulombGroundProjection_norm_sq_le_of_orthogonal_cutoff m Y hnZ F hδ₀ hcut
    (formEmbedding n v) horth
  calc
    _ = g * (‖formEmbedding n v‖ ^ 2 - δ * ‖formEmbedding n v‖ ^ 2) := by
      rw [closedMass_eq_norm_sq_formEmbedding]
      ring
    _ ≤ g * (‖formEmbedding n v‖ ^ 2 - ‖coulombGroundProjection m Y hnZ (formEmbedding n v)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hproj _) hg.le
    _ ≤ _ := hgap v

end Isomerization
