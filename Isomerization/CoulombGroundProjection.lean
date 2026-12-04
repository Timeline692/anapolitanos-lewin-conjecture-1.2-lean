import Isomerization.ClosedExteriorGap
import Isomerization.CoulombGroundState

open ContinuousLinearMap
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem completeSpace_coulombHamiltonianGroundEigenspace (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    CompleteSpace (coulombHamiltonianGroundEigenspace m Y n) := by
  letI := finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge m Y hnZ
  exact FiniteDimensional.complete ℂ _

/-- The physical orthogonal projection onto the ground eigenspace. -/
def coulombGroundProjection (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection

theorem coulombGroundProjection_mem (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (f : FermionHilbertL2 n) :
    coulombGroundProjection m Y hnZ f ∈ coulombHamiltonianGroundEigenspace m Y n := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection_apply_mem f

theorem coulombGroundProjection_eq_self_of_mem (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) {f : FermionHilbertL2 n}
    (hf : f ∈ coulombHamiltonianGroundEigenspace m Y n) :
    coulombGroundProjection m Y hnZ f = f := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection_eq_self_iff.mpr hf

theorem sub_coulombGroundProjection_mem_orthogonal (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) (f : FermionHilbertL2 n) :
    f - coulombGroundProjection m Y hnZ f ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).sub_starProjection_mem_orthogonal f

theorem coulombGroundProjection_norm_apply_le (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) (f : FermionHilbertL2 n) :
    ‖coulombGroundProjection m Y hnZ f‖ ≤ ‖f‖ := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).norm_starProjection_apply_le f

theorem coulombGroundProjection_apply_eq_zero_of_orthogonal (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) {f : FermionHilbertL2 n}
    (hf : f ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ) :
    coulombGroundProjection m Y hnZ f = 0 := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace m Y hnZ
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection_apply_eq_zero_iff.mpr hf

/-- Perturbing a vector perpendicular to the ground space creates a projected
component no larger than the physical perturbation. -/
theorem coulombGroundProjection_norm_apply_le_norm_sub_of_orthogonal (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) (f z : FermionHilbertL2 n)
    (hz : z ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ) :
    ‖coulombGroundProjection m Y hnZ f‖ ≤ ‖f - z‖ := by
  have h := coulombGroundProjection_norm_apply_le m Y hnZ (f - z)
  rwa [map_sub, coulombGroundProjection_apply_eq_zero_of_orthogonal m Y hnZ hz, sub_zero] at h

/-- Lift projected physical vectors continuously into the Coulomb form domain. -/
def coulombGroundProjectionLift (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    FermionHilbertL2 n →L[ℂ] sobolevGraphClosure n :=
  (coulombWeakSolution m Y n).comp
    (((fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n : ℝ) : ℂ) •
      coulombGroundProjection m Y hnZ)

theorem formEmbedding_coulombGroundProjectionLift (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) (f : FermionHilbertL2 n) :
    formEmbedding n (coulombGroundProjectionLift m Y hnZ f) = coulombGroundProjection m Y hnZ f := by
  let p := coulombGroundProjection m Y hnZ f
  have hp : (p, (fragmentGroundEnergy m Y n : ℂ) • p) ∈ (coulombHamiltonian m Y n).graph :=
    coulombGroundProjection_mem m Y hnZ f
  have heq := mem_coulombHamiltonian_graph.mp hp
  rw [← sub_smul] at heq
  simpa only [coulombGroundProjectionLift, comp_apply, smul_apply, Complex.ofReal_sub] using heq.symm

theorem coulombGroundProjectionLift_mem (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) (f : FermionHilbertL2 n) :
    coulombGroundProjectionLift m Y hnZ f ∈ closedFragmentGroundSpace m Y n := by
  rw [mem_closedFragmentGroundSpace, formEmbedding_coulombGroundProjectionLift]
  exact coulombGroundProjection_mem m Y hnZ f

/-- The physical energy form with its ground energy subtracted. -/
def closedFragmentGroundExcessPair (m : Molecule) (Y : Configuration m) (n : ℕ) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedShiftedElectronicPair m Y n (coulombFormShift m n) -
    (((fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n : ℝ) : ℂ)) • closedMassPair n

set_option maxHeartbeats 1000000 in
theorem closedFragmentGroundExcessPair_hermitian (m : Molecule) (Y : Configuration m) (n : ℕ)
    (v u : sobolevGraphClosure n) :
    conj (closedFragmentGroundExcessPair m Y n v u) = closedFragmentGroundExcessPair m Y n u v := by
  simp only [closedFragmentGroundExcessPair, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal]
  change star (closedShiftedElectronicPair m Y n (coulombFormShift m n) v u) -
    _ * star (closedMassPair n v u) = _
  rw [closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n) v u,
    closedMassPair_hermitian v u]

theorem closedFragmentGroundExcessPair_diag_re (m : Molecule) (Y : Configuration m) (n : ℕ)
    (v : sobolevGraphClosure n) :
    (closedFragmentGroundExcessPair m Y n v v).re =
      closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v := by
  rw [closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
  simp only [closedFragmentGroundExcessPair, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, closedMass, nuclearEnergyShift]
  ring

/-- Ground vectors pair to zero against every form-domain test vector in the
energy form with the ground energy subtracted. -/
theorem closedFragmentGroundExcessPair_apply_ground (m : Molecule) (Y : Configuration m)
    (n : ℕ) (v u : sobolevGraphClosure n) (hu : u ∈ closedFragmentGroundSpace m Y n) :
    closedFragmentGroundExcessPair m Y n v u = 0 := by
  have h := (coulombHamiltonian_graph_iff_form m Y n u _).mp
    ((mem_closedFragmentGroundSpace m Y n u).mp hu) v
  rw [inner_smul_right] at h
  simp only [closedFragmentGroundExcessPair, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, closedMassPair_eq_physical,
    Complex.ofReal_sub, sub_mul]
  linear_combination h

theorem closedFragmentGroundExcessPair_ground_apply (m : Molecule) (Y : Configuration m)
    (n : ℕ) (v u : sobolevGraphClosure n) (hu : u ∈ closedFragmentGroundSpace m Y n) :
    closedFragmentGroundExcessPair m Y n u v = 0 := by
  rw [← closedFragmentGroundExcessPair_hermitian, closedFragmentGroundExcessPair_apply_ground m Y n v u hu,
    map_zero]

theorem closedFragmentGroundExcessPair_sub_ground_self (m : Molecule) (Y : Configuration m)
    (n : ℕ) (v u : sobolevGraphClosure n) (hu : u ∈ closedFragmentGroundSpace m Y n) :
    closedFragmentGroundExcessPair m Y n (v - u) (v - u) =
      closedFragmentGroundExcessPair m Y n v v := by
  simp only [map_sub, ContinuousLinearMap.sub_apply,
    closedFragmentGroundExcessPair_apply_ground m Y n _ u hu,
    closedFragmentGroundExcessPair_ground_apply m Y n _ u hu, sub_zero]

private theorem closedFragmentGroundExcessPair_diag_real_smul (m : Molecule)
    (Y : Configuration m) (n : ℕ) (r : ℝ) (v : sobolevGraphClosure n) :
    (closedFragmentGroundExcessPair m Y n ((r : ℂ) • v) ((r : ℂ) • v)).re =
      r ^ 2 * (closedFragmentGroundExcessPair m Y n v v).re := by
  rw [map_smul, ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply]
  simp only [show (starRingEnd ℂ) (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

set_option maxHeartbeats 1000000 in
/-- A positive spectral gap holds on every form-domain vector physically
orthogonal to the ground eigenspace, with its full squared mass. -/
theorem coulombHamiltonian_groundFormGap_unnormalized_of_le_charge (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ v : sobolevGraphClosure n,
      formEmbedding n v ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ →
      g * ‖formEmbedding n v‖ ^ 2 ≤ (closedFragmentGroundExcessPair m Y n v v).re := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundFormGap_of_le_charge m Y hnZ
  refine ⟨g, hg, fun v horth => ?_⟩
  by_cases hv : ‖formEmbedding n v‖ = 0
  · have he : v = 0 := formEmbedding_injective n ((norm_eq_zero.mp hv).trans (map_zero _).symm)
    simp [he]
  let r := ‖formEmbedding n v‖
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let u := ((r⁻¹ : ℝ) : ℂ) • v
  have hu : ‖formEmbedding n u‖ = 1 := by
    rw [show formEmbedding n u = ((r⁻¹ : ℝ) : ℂ) • formEmbedding n v from map_smul _ _ _,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu, one_pow]
  have hlow := hgap u hu (fun f _ hf => by
    have hz : inner ℂ f (formEmbedding n v) = 0 := horth f hf
    rw [show formEmbedding n u = ((r⁻¹ : ℝ) : ℂ) • formEmbedding n v from map_smul _ _ _,
      inner_smul_right, hz, mul_zero])
  rw [← closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Y n (coulombFormShift m n) u hm] at hlow
  have hshift : g ≤ (closedFragmentGroundExcessPair m Y n u u).re := by
    rw [closedFragmentGroundExcessPair_diag_re, hm, mul_one]
    linarith only [hlow]
  dsimp only [u] at hshift
  rw [closedFragmentGroundExcessPair_diag_real_smul, inv_pow, ← div_eq_inv_mul] at hshift
  exact (le_div_iff₀ (pow_pos hr 2)).mp hshift

/-- The actual Coulomb form dominates the ground energy plus a positive gap
times the physical mass outside the ground projection. -/
theorem coulombHamiltonian_groundProjectionGap_of_le_charge (m : Molecule)
    (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ v : sobolevGraphClosure n,
      g * (‖formEmbedding n v‖ ^ 2 - ‖coulombGroundProjection m Y hnZ (formEmbedding n v)‖ ^ 2) ≤
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundFormGap_unnormalized_of_le_charge m Y hnZ
  refine ⟨g, hg, fun v => ?_⟩
  let f := formEmbedding n v
  let p := coulombGroundProjection m Y hnZ f
  let u := coulombGroundProjectionLift m Y hnZ f
  have hp : p ∈ coulombHamiltonianGroundEigenspace m Y n := coulombGroundProjection_mem m Y hnZ f
  have horth : f - p ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ :=
    sub_coulombGroundProjection_mem_orthogonal m Y hnZ f
  have hdiff : formEmbedding n (v - u) = f - p := by
    rw [map_sub, show formEmbedding n u = p from formEmbedding_coulombGroundProjectionLift m Y hnZ f]
  have hlow := hgap (v - u) (hdiff.symm ▸ horth)
  rw [hdiff, closedFragmentGroundExcessPair_sub_ground_self m Y n v u
    (coulombGroundProjectionLift_mem m Y hnZ f), closedFragmentGroundExcessPair_diag_re] at hlow
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (f - p) (horth p hp)
  rw [show p + (f - p) = f by abel] at hPyth
  have hnorm : ‖f‖ ^ 2 - ‖p‖ ^ 2 = ‖f - p‖ ^ 2 := by
    simpa only [pow_two, add_sub_cancel_left] using congrArg (fun x => x - ‖p‖ * ‖p‖) hPyth
  change g * (‖f‖ ^ 2 - ‖p‖ ^ 2) ≤ _
  rwa [hnorm]

end Isomerization
