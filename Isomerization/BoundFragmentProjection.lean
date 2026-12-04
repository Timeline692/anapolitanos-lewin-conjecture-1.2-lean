import Isomerization.ClusterDirichletDomain
import Isomerization.CoulombGroundProjection

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The physical ground eigenspace is finite-dimensional for every
strictly bound occupation, including a bound negative ion. -/
theorem finiteDimensional_coulombHamiltonianGroundEigenspace_of_binding
    (m : Molecule) (Y : Configuration m)
    (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    FiniteDimensional ℂ (coulombHamiltonianGroundEigenspace m Y n) := by
  letI := finiteDimensional_closedFragmentGroundSpace_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_binding m Y hbinding)
  let L : closedFragmentGroundSpace m Y n →ₗ[ℂ] coulombHamiltonianGroundEigenspace m Y n :=
    ((formEmbedding n).toLinearMap.comp (closedFragmentGroundSpace m Y n).subtype).codRestrict _
      fun u => (mem_closedFragmentGroundSpace m Y n u.val).mp u.property
  apply FiniteDimensional.of_surjective L
  intro f
  let E : ℂ := fragmentGroundEnergy m Y n
  have hg : (f.val, E • f.val) ∈ (coulombHamiltonian m Y n).graph := f.property
  let u := coulombWeakSolution m Y n (E • f.val - (nuclearEnergyShift m Y n : ℂ) • f.val)
  have he : f.val = formEmbedding n u := mem_coulombHamiltonian_graph.mp hg
  have hu : u ∈ closedFragmentGroundSpace m Y n := by
    apply (mem_closedFragmentGroundSpace m Y n u).mpr
    change (formEmbedding n u, E • formEmbedding n u) ∈ (coulombHamiltonian m Y n).graph
    rw [← he]
    exact hg
  exact ⟨⟨u, hu⟩, Subtype.ext he.symm⟩

theorem completeSpace_coulombHamiltonianGroundEigenspace_of_binding (m : Molecule)
    (Y : Configuration m)
    (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    CompleteSpace (coulombHamiltonianGroundEigenspace m Y n) := by
  letI := finiteDimensional_coulombHamiltonianGroundEigenspace_of_binding m Y hbinding
  exact FiniteDimensional.complete ℂ _

section Projection

variable (m : Molecule) (Y : Configuration m)
  (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))

/-- Orthogonal projection onto the ground eigenspace at a bound occupation. -/
def coulombGroundProjectionOfBinding : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y hbinding
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection

theorem coulombGroundProjectionOfBinding_mem (f : FermionHilbertL2 n) :
    coulombGroundProjectionOfBinding m Y hbinding f ∈ coulombHamiltonianGroundEigenspace m Y n := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y hbinding
  exact (coulombHamiltonianGroundEigenspace m Y n).starProjection_apply_mem f

theorem sub_coulombGroundProjectionOfBinding_mem_orthogonal (f : FermionHilbertL2 n) :
    f - coulombGroundProjectionOfBinding m Y hbinding f ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y hbinding
  exact (coulombHamiltonianGroundEigenspace m Y n).sub_starProjection_mem_orthogonal f

theorem coulombGroundProjectionOfBinding_norm_apply_le (f : FermionHilbertL2 n) :
    ‖coulombGroundProjectionOfBinding m Y hbinding f‖ ≤ ‖f‖ := by
  letI := completeSpace_coulombHamiltonianGroundEigenspace_of_binding m Y hbinding
  exact (coulombHamiltonianGroundEigenspace m Y n).norm_starProjection_apply_le f

/-- The projection at bounded occupations agrees with the projection through
neutrality whenever both are available. -/
theorem coulombGroundProjectionOfBinding_eq_of_le_charge (hnZ : n ≤ m.electrons) :
    coulombGroundProjectionOfBinding m Y hbinding = coulombGroundProjection m Y hnZ := rfl

/-- Continuous lift of a projected physical vector to the form domain. -/
def coulombGroundProjectionLiftOfBinding : FermionHilbertL2 n →L[ℂ] sobolevGraphClosure n :=
  (coulombWeakSolution m Y n).comp
    (((fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n : ℝ) : ℂ) •
      coulombGroundProjectionOfBinding m Y hbinding)

theorem formEmbedding_coulombGroundProjectionLiftOfBinding (f : FermionHilbertL2 n) :
    formEmbedding n (coulombGroundProjectionLiftOfBinding m Y hbinding f) =
      coulombGroundProjectionOfBinding m Y hbinding f := by
  let p := coulombGroundProjectionOfBinding m Y hbinding f
  have hp : (p, (fragmentGroundEnergy m Y n : ℂ) • p) ∈ (coulombHamiltonian m Y n).graph :=
    coulombGroundProjectionOfBinding_mem m Y hbinding f
  have he := mem_coulombHamiltonian_graph.mp hp
  rw [← sub_smul] at he
  simpa only [coulombGroundProjectionLiftOfBinding, comp_apply, smul_apply, Complex.ofReal_sub] using he.symm

theorem coulombGroundProjectionLiftOfBinding_mem (f : FermionHilbertL2 n) :
    coulombGroundProjectionLiftOfBinding m Y hbinding f ∈ closedFragmentGroundSpace m Y n := by
  rw [mem_closedFragmentGroundSpace, formEmbedding_coulombGroundProjectionLiftOfBinding]
  exact coulombGroundProjectionOfBinding_mem m Y hbinding f

include hbinding

/-- Positive normalized form gap for an arbitrary strictly bound occupation. -/
theorem coulombHamiltonian_groundFormGap_of_binding :
    ∃ g > 0, ∀ v : sobolevGraphClosure n, ‖formEmbedding n v‖ = 1 →
      (∀ f : FermionHilbertL2 n, ‖f‖ = 1 →
        (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph →
        inner ℂ f (formEmbedding n v) = 0) →
      fragmentGroundEnergy m Y n + g ≤ closedFragmentTrialEnergy m Y n (coulombFormShift m n) v :=
  exists_closedFragment_groundEigenGap_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_binding m Y hbinding)

set_option maxHeartbeats 1000000 in
/-- The strictly bound fragment gap controls the full physical mass in the
orthogonal complement of its ground eigenspace. -/
theorem coulombHamiltonian_groundFormGap_unnormalized_of_binding :
    ∃ g > 0, ∀ v : sobolevGraphClosure n,
      formEmbedding n v ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ →
      g * ‖formEmbedding n v‖ ^ 2 ≤ (closedFragmentGroundExcessPair m Y n v v).re := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundFormGap_of_binding m Y hbinding
  refine ⟨g, hg, fun v horth => ?_⟩
  by_cases hv : ‖formEmbedding n v‖ = 0
  · have he : v = 0 := formEmbedding_injective n ((norm_eq_zero.mp hv).trans (map_zero _).symm)
    simp [he]
  let r := ‖formEmbedding n v‖
  have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  let u := ((r⁻¹ : ℝ) : ℂ) • v
  have hU : formEmbedding n u = ((r⁻¹ : ℝ) : ℂ) • formEmbedding n v := map_smul _ _ _
  have hu : ‖formEmbedding n u‖ = 1 := by
    rw [hU, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu, one_pow]
  have hlow := hgap u hu (fun f _ hf => by
    have hz : inner ℂ f (formEmbedding n v) = 0 := horth f hf
    rw [hU, inner_smul_right, hz, mul_zero])
  rw [← closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Y n (coulombFormShift m n) u hm] at hlow
  have hshift : g ≤ (closedFragmentGroundExcessPair m Y n u u).re := by
    rw [closedFragmentGroundExcessPair_diag_re, hm, mul_one]
    linarith only [hlow]
  have hscale : (closedFragmentGroundExcessPair m Y n u u).re =
      r⁻¹ ^ 2 * (closedFragmentGroundExcessPair m Y n v v).re := by
    rw [closedFragmentGroundExcessPair_diag_re, closedFragmentGroundExcessPair_diag_re]
    dsimp only [u]
    rw [closedFragmentEnergyForm_smul_real, closedMass_smul_real]
    ring
  rw [hscale, inv_pow, ← div_eq_inv_mul] at hshift
  exact (le_div_iff₀ (pow_pos hr 2)).mp hshift

/-- The physical Coulomb form controls the ground projection defect for
every strictly bound fragment occupation. -/
theorem coulombHamiltonian_groundProjectionGap_of_binding :
    ∃ g > 0, ∀ v : sobolevGraphClosure n,
      g * (‖formEmbedding n v‖ ^ 2 -
        ‖coulombGroundProjectionOfBinding m Y hbinding (formEmbedding n v)‖ ^ 2) ≤
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundFormGap_unnormalized_of_binding m Y hbinding
  refine ⟨g, hg, fun v => ?_⟩
  let f := formEmbedding n v
  let p := coulombGroundProjectionOfBinding m Y hbinding f
  let u := coulombGroundProjectionLiftOfBinding m Y hbinding f
  have hp : p ∈ coulombHamiltonianGroundEigenspace m Y n := coulombGroundProjectionOfBinding_mem m Y hbinding f
  have horth : f - p ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ :=
    sub_coulombGroundProjectionOfBinding_mem_orthogonal m Y hbinding f
  have hdiff : formEmbedding n (v - u) = f - p := by
    rw [map_sub, show formEmbedding n u = p from formEmbedding_coulombGroundProjectionLiftOfBinding m Y hbinding f]
  have hlow := hgap (v - u) (hdiff.symm ▸ horth)
  rw [hdiff, closedFragmentGroundExcessPair_sub_ground_self m Y n v u
    (coulombGroundProjectionLiftOfBinding_mem m Y hbinding f), closedFragmentGroundExcessPair_diag_re] at hlow
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (f - p) (horth p hp)
  rw [show p + (f - p) = f by abel] at hPyth
  have hnorm : ‖f‖ ^ 2 - ‖p‖ ^ 2 = ‖f - p‖ ^ 2 := by
    simpa only [pow_two, add_sub_cancel_left] using congrArg (fun x => x - ‖p‖ * ‖p‖) hPyth
  change g * (‖f‖ ^ 2 - ‖p‖ ^ 2) ≤ _
  rwa [hnorm]

end Projection

end Isomerization
