import Isomerization.DirichletFormLocality

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem closedDirichletFormDomain_mono {A B : Set (Positions n)} (hAB : A ⊆ B) :
    closedDirichletFormDomain A ≤ closedDirichletFormDomain B := by
  intro u hu
  change u ∈ (closedDirichletFormDomain B : Set (sobolevGraphClosure n))
  rw [closedDirichletFormDomain_carrier]
  have h : u ∈ (closedDirichletFormDomain A : Set (sobolevGraphClosure n)) := hu
  rw [closedDirichletFormDomain_carrier] at h
  have hincl : {ψ : FermionFormCore n | ∀ s x, ψ.val s x ≠ 0 → x ∈ A} ⊆
      {ψ : FermionFormCore n | ∀ s x, ψ.val s x ≠ 0 → x ∈ B} := by
    intro ψ hψ s x hx
    exact hAB (hψ s x hx)
  exact closure_mono (image_mono hincl) h

/-- Restriction to a smaller domain can only increase the mass-one Rayleigh bottom. -/
theorem closedDirichletGroundEnergy_le_of_subset (m : Molecule) (Y : Configuration m)
    {A B : Set (Positions n)} (hAB : A ⊆ B) (hne : (dirichletTrialEnergies m Y A).Nonempty) :
    closedDirichletGroundEnergy m Y B ≤ closedDirichletGroundEnergy m Y A := by
  apply le_csInf hne
  rintro _ ⟨u, ⟨hu, hm⟩, rfl⟩
  apply csInf_le ⟨fragmentGroundEnergy m Y n, fun _ =>
    fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩
  exact ⟨u, ⟨closedDirichletFormDomain_mono hAB hu, hm⟩, rfl⟩

private theorem dirichlet_sesquilinear_sum_diagonal
    (D : sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ)
    (v : ι → sobolevGraphClosure n) (hD : ∀ i j, i ≠ j → D (v i) (v j) = 0) :
    D (∑ i, v i) (∑ i, v i) = ∑ i, D (v i) (v i) := by
  classical
  have hL : D (∑ i, v i) = ∑ i, D (v i) := map_sum D v Finset.univ
  rw [hL, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  exact Finset.sum_eq_single i (fun j _ hj => hD i j (Ne.symm hj))
    (fun hi => (hi (Finset.mem_univ i)).elim)

/-- Both Dirichlet physical mass and total energy add exactly across sectors
with disjoint closures. -/
theorem closedDirichletForm_mass_energy_sum (m : Molecule) (Y : Configuration m)
    (A : ι → Set (Positions n)) (hsep : ∀ i j, i ≠ j → Disjoint (closure (A i)) (closure (A j)))
    (v : ι → sobolevGraphClosure n) (hv : ∀ i, v i ∈ closedDirichletFormDomain (A i)) :
    closedMass (∑ i, v i) = ∑ i, closedMass (v i) ∧
      closedFragmentEnergyForm m Y n (∑ i, v i) = ∑ i, closedFragmentEnergyForm m Y n (v i) := by
  constructor
  · unfold closedMass
    rw [dirichlet_sesquilinear_sum_diagonal (closedMassPair n) v (fun i j hij =>
      closedMassPair_eq_zero_of_disjoint_closures (hsep i j hij) (hv i) (hv j)), Complex.re_sum]
  · unfold closedFragmentEnergyForm
    let C := nuclearRepulsion m Y - 1
    change (closedShiftedElectronicPair m Y n C (∑ i, v i) (∑ i, v i)).re =
      ∑ i, (closedShiftedElectronicPair m Y n C (v i) (v i)).re
    rw [dirichlet_sesquilinear_sum_diagonal (closedShiftedElectronicPair m Y n C) v (fun i j hij =>
      closedShiftedElectronicPair_eq_zero_of_disjoint_closures m Y C (hsep i j hij) (hv i) (hv j)),
      Complex.re_sum]

/-- Every component of a minimizer has either zero mass or the minimizing
Rayleigh quotient. At least one component gives a normalized sector minimizer. -/
theorem exists_closedDirichlet_sector_minimizer_of_sum (m : Molecule) (Y : Configuration m)
    (A : ι → Set (Positions n)) (hsep : ∀ i j, i ≠ j → Disjoint (closure (A i)) (closure (A j)))
    (v : ι → sobolevGraphClosure n) (hv : ∀ i, v i ∈ closedDirichletFormDomain (A i))
    (hm : closedMass (∑ i, v i) = 1)
    (he : closedFragmentEnergyForm m Y n (∑ i, v i) = closedDirichletGroundEnergy m Y (⋃ i, A i)) :
    ∃ i, ∃ w ∈ closedDirichletFormDomain (A i), closedMass w = 1 ∧
      closedFragmentEnergyForm m Y n w = closedDirichletGroundEnergy m Y (⋃ i, A i) ∧
      closedDirichletGroundEnergy m Y (A i) = closedDirichletGroundEnergy m Y (⋃ i, A i) := by
  classical
  let E := closedDirichletGroundEnergy m Y (⋃ i, A i)
  obtain ⟨hmass, henergy⟩ := closedDirichletForm_mass_energy_sum m Y A hsep v hv
  have hmSum : (∑ i, closedMass (v i)) = 1 := hmass.symm.trans hm
  have heSum : (∑ i, closedFragmentEnergyForm m Y n (v i)) = E := henergy.symm.trans he
  have hNonnegMass (i : ι) : 0 ≤ closedMass (v i) := by
    rw [closedMass_eq_norm_sq_formEmbedding]
    positivity
  let excess (i : ι) := closedFragmentEnergyForm m Y n (v i) - E * closedMass (v i)
  have hexcess (i : ι) : 0 ≤ excess i := by
    by_cases h : 0 < closedMass (v i)
    · have hu : v i ∈ closedDirichletFormDomain (⋃ j, A j) :=
        closedDirichletFormDomain_mono (subset_iUnion A i) (hv i)
      have hq := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y hu h).2
      exact sub_nonneg.mpr ((le_div_iff₀ h).mp hq)
    · have hzMass := le_antisymm (not_lt.mp h) (hNonnegMass i)
      rw [closedMass_eq_norm_sq_formEmbedding] at hzMass
      have hZero := norm_eq_zero.mp (pow_eq_zero hzMass)
      have hz : v i = 0 := formEmbedding_injective n (hZero.trans (map_zero _).symm)
      simp [excess, hz, closedFragmentEnergyForm, closedMass]
  have hSum : (∑ i, excess i) = 0 := by
    simp only [excess, Finset.sum_sub_distrib, ← Finset.mul_sum, heSum, hmSum, mul_one, sub_self]
  have hAll : ∀ i, excess i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hexcess j)).mp hSum i (Finset.mem_univ i)
  obtain ⟨i, hip⟩ : ∃ i, 0 < closedMass (v i) := by
    by_contra! h
    have hle : (∑ i, closedMass (v i)) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    rw [hmSum] at hle
    exact (not_le_of_gt zero_lt_one) hle
  have hRayleigh := div_energy_mem_dirichletTrialEnergies m Y (hv i) hip
  have hq : closedFragmentEnergyForm m Y n (v i) / closedMass (v i) = E :=
    (div_eq_iff hip.ne').mpr (sub_eq_zero.mp (hAll i))
  rw [hq] at hRayleigh
  obtain ⟨w, ⟨hw, hwm⟩, hwe⟩ := hRayleigh
  have hActive : (dirichletTrialEnergies m Y (A i)).Nonempty := ⟨E, w, ⟨hw, hwm⟩, hwe⟩
  refine ⟨i, w, hw, hwm, hwe, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨fragmentGroundEnergy m Y n, fun _ =>
      fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩ ⟨w, ⟨hw, hwm⟩, hwe⟩
  · exact closedDirichletGroundEnergy_le_of_subset m Y (subset_iUnion A i) hActive

end Isomerization
