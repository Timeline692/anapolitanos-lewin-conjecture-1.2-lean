import Isomerization.CoreMollification
import Isomerization.GlobalL2Compactness
import Isomerization.GroundSpectralGap
import Isomerization.GroundTrialTightness
import Isomerization.LocalMollifierCompactness

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem continuous_realTranslatedKernelL2 (η : Positions n → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    Continuous (realTranslatedKernelL2 η hη.continuous hηc) := by
  let ηC (x : Positions n) : ℂ := η x
  have hd : ContDiff ℝ ∞ ηC := Complex.ofRealCLM.contDiff.comp hη
  have hs : HasCompactSupport ηC := hηc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  let A : ℝ := ∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ ηC x (coordinateDirection i j)‖ ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply continuous_realTranslatedKernelL2_of_estimate η hη.continuous hηc
    (C := (n : ℝ) * A) (mul_nonneg (Nat.cast_nonneg _) hA)
  intro v
  exact (integral_norm_sub_add_sq_le ηC hd hs v).trans_eq (by ring)

private theorem coordinateDerivative_integral_le_kineticEnergy
    (ψ : FermionFormCore n) (s : Spins n) :
    (∫ x, ∑ i, ∑ j : Fin 3, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i j)‖ ^ 2) ≤
      kineticEnergy ψ.val := by
  have hi (i : Fin n) : Integrable
      (fun x => ∑ j : Fin 3, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i j)‖ ^ 2) := by
    apply integrable_finset_sum
    intro j _
    exact continuous_compact_mass_integrable
      (((ψ.property.2 s).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((ψ.property.2 s).2.fderiv_apply ℝ (coordinateDirection i j))
  rw [integral_finset_sum _ (fun i _ => hi i)]
  change (∑ i, electronKineticEnergy ψ.val s i) ≤ ∑ t, ∑ i, electronKineticEnergy ψ.val t i
  exact Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun i _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s)

/-- Uniform mass and kinetic bounds yield physical L² total boundedness
when the fermionic core sequence also has uniformly tight mass. -/
theorem totallyBounded_fermionCoreToL2_of_mass_kinetic_tight (ψ : ℕ → FermionFormCore n)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hm : ∀ j, mass (ψ j).val ≤ M ^ 2) (ht : ∀ j, kineticEnergy (ψ j).val ≤ T)
    (htight : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) R)ᶜ, ‖(ψ j).val s x‖ ^ 2) ≤ ε) :
    TotallyBounded (range fun j => fermionCoreToL2 n (ψ j)) := by
  have hMem (j : ℕ) (s : Spins n) : MemLp ((ψ j).val s) 2 volume :=
    ((ψ j).property.2 s).1.continuous.memLp_of_hasCompactSupport ((ψ j).property.2 s).2
  have hlocal (s : Spins n) (R : ℝ) (_ : 0 < R) : TotallyBounded (range fun j =>
      ((hMem j s).restrict (closedBall (0 : Positions n) R)).toLp ((ψ j).val s)) := by
    let f (j : ℕ) := (ψ j).val s
    have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := ((ψ j).property.2 s).1
    have hfc (j : ℕ) : HasCompactSupport (f j) := ((ψ j).property.2 s).2
    apply totallyBounded_range_restrictL2_of_mollification (isCompact_closedBall 0 R)
      f (fun j => (hf j).continuous) hfc (fun j => hMem j s) hM
    · intro j
      change ‖compactFunctionL2 (f j) (hf j).continuous (hfc j)‖ ≤ M
      apply (sq_le_sq₀ (norm_nonneg _) hM).mp
      rw [compactFunctionL2_norm_sq]
      calc
        _ ≤ mass (ψ j).val := Finset.single_le_sum (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ s)
        _ ≤ _ := hm j
    · intro ε hε
      obtain ⟨η, hη, hηc, hApprox⟩ := exists_core_mollifier_approximation f hf hfc hT
        (fun j => (coordinateDerivative_integral_le_kineticEnergy (ψ j) s).trans (ht j)) hε
      exact ⟨η, hη.continuous, hηc, continuous_realTranslatedKernelL2 η hη hηc, hApprox⟩
  exact totallyBounded_fermionCoreToL2_of_local_and_tight ψ hMem hlocal htight

/-- A strict one-electron binding inequality makes every normalized minimizing
sequence compact in the physical `L²` space. -/
theorem coreMinimizingSeqPhysicalCompact_of_binding (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    CoreMinimizingSeqPhysicalCompact m Y n := by
  intro ψ hm hEnergy
  have hψ (j : ℕ) : testState (ψ j).val := ⟨(ψ j).property.1, (ψ j).property.2, hm j⟩
  obtain ⟨T, hT, ht⟩ := fragment_minimizing_sequence_kinetic_bounded m Y hψ hEnergy
  have htot := totallyBounded_fermionCoreToL2_of_mass_kinetic_tight ψ zero_le_one hT
    (fun j => by rw [hm j, one_pow]) ht
    (fun ε hε => fragment_minimizing_sequence_tight_of_binding m Y hbinding hψ hEnergy hε)
  have hK := htot.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨u, _, φ, hφ, hu⟩ := hK.isSeqCompact
    (fun j => subset_closure (mem_range_self j))
  exact ⟨φ, u, hφ, hu⟩

theorem coreMinimizingSeqPhysicalCompact_of_le_charge (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons) : CoreMinimizingSeqPhysicalCompact m Y n :=
  coreMinimizingSeqPhysicalCompact_of_binding m Y (fragmentGroundEnergy_lt_prev_of_le_charge m Y hnZ)

/-- Any positive bound occupation, including a bound negative ion, has a
normalized eigenvector at the physical spectral bottom. -/
theorem coulombHamiltonian_groundEigen_of_binding (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    ∃ f : FermionHilbertL2 n, ‖f‖ = 1 ∧
      (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph := by
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_binding m Y hbinding)
  exact ⟨formEmbedding n u, hu.1, coulombHamiltonian_graph_of_groundMinimizer m Y n u hu.1 hu.2⟩

/-- The bottom of the self-adjoint Coulomb Hamiltonian is attained at every
occupation through neutrality. -/
theorem coulombHamiltonian_groundEigen_of_le_charge (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons) :
    ∃ f : FermionHilbertL2 n, ‖f‖ = 1 ∧
      (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph :=
  coulombHamiltonian_groundEigen_of_binding m Y (fragmentGroundEnergy_lt_prev_of_le_charge m Y hnZ)

/-- The closed form has a positive gap on the orthogonal complement of the
actual ground eigenspace at every occupation through neutrality. -/
theorem coulombHamiltonian_groundFormGap_of_le_charge (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : sobolevGraphClosure n, ‖formEmbedding n v‖ = 1 →
      (∀ f : FermionHilbertL2 n, ‖f‖ = 1 →
        (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph →
        inner ℂ f (formEmbedding n v) = 0) →
      fragmentGroundEnergy m Y n + g ≤ closedFragmentTrialEnergy m Y n (coulombFormShift m n) v :=
  exists_closedFragment_groundEigenGap_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y hnZ)

/-- The physical ground eigenspace, given by the graph of the Hamiltonian. -/
def coulombHamiltonianGroundEigenspace (m : Molecule) (Y : Configuration m) (n : ℕ) :
    Submodule ℂ (FermionHilbertL2 n) :=
  (coulombHamiltonian m Y n).graph.comap
    (LinearMap.id.prod ((fragmentGroundEnergy m Y n : ℂ) • LinearMap.id))

/-- The physical ground eigenspace has finite dimension through neutral occupation. -/
theorem finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge
    (m : Molecule) (Y : Configuration m) {n : ℕ} (hnZ : n ≤ m.electrons) :
    FiniteDimensional ℂ (coulombHamiltonianGroundEigenspace m Y n) := by
  letI := finiteDimensional_closedFragmentGroundSpace_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y hnZ)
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

end Isomerization
