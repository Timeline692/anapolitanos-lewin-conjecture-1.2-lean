import Isomerization.MultiClusterAssignedCrossEnergy

open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem assignedFragmentCrossCoulomb_comm (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (x : Positions n) (a b : ι) :
    assignedFragmentCrossCoulomb m Y ν σ x a b = assignedFragmentCrossCoulomb m Y ν σ x b a := by
  rw [assignedFragmentCrossCoulomb, assignedFragmentCrossCoulomb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (moleculeCoulombParticleCharge m n j), dist_comm]

open private assignedFragmentCoulombField_eq_compl from Isomerization.MultiClusterIonicFieldChange in
set_option maxHeartbeats 4800000 in
/-- The true two-group cross interaction obtained by collecting every
fragment except the spectator equals the exact fine-assignment field of
that spectator. It holds on all electron configurations. -/
theorem assignedClusterCrossPotential_groupedSpectator_eq_field
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (g : ι → Bool) (hg : ∀ b, g b = true ↔ b = a) (x : Positions n) :
    assignedClusterCrossPotential m Y (g ∘ ν) (g ∘ σ) x = assignedFragmentCoulombField m Y ν σ x a := by
  classical
  have hEq : assignedCoulombParticleIndices m (g ∘ ν) (g ∘ σ) true = assignedCoulombParticleIndices m ν σ a := by
    ext j
    simp only [mem_assignedCoulombParticleIndices]
    cases j <;> exact hg _
  have hCompl : assignedCoulombParticleIndices m (g ∘ ν) (g ∘ σ) false =
      (assignedCoulombParticleIndices m ν σ a)ᶜ := by
    ext j
    rw [Finset.mem_compl, ← hEq]
    simp only [mem_assignedCoulombParticleIndices]
    cases (j.elim (g ∘ ν) (g ∘ σ)) <;> simp
  have hBool : assignedClusterCrossPotential m Y (g ∘ ν) (g ∘ σ) x =
      assignedFragmentCrossCoulomb m Y (g ∘ ν) (g ∘ σ) x true false := by
    rw [assignedClusterCrossPotential_eq_orientedFragmentSum, Fintype.sum_bool]
    have h₁ : (Finset.univ : Finset Bool).erase true = {false} := by decide
    have h₂ : (Finset.univ : Finset Bool).erase false = {true} := by decide
    rw [h₁, h₂, Finset.sum_singleton, Finset.sum_singleton,
      assignedFragmentCrossCoulomb_comm m Y (g ∘ ν) (g ∘ σ) x false true]
    ring
  rw [hBool, assignedFragmentCrossCoulomb, hEq, hCompl, assignedFragmentCoulombField_eq_compl]
  rfl

/-- With exactly three fine labels, the spectator field splits into the two
literal pair interactions. -/
theorem assignedFragmentCoulombField_eq_two_pair_cross
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) {a b k : ι} (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k)
    (hAll : ∀ i, i = a ∨ i = b ∨ i = k) :
    assignedFragmentCoulombField m Y ν σ x k =
      assignedFragmentCrossCoulomb m Y ν σ x a k + assignedFragmentCrossCoulomb m Y ν σ x b k := by
  have hLabels : (Finset.univ : Finset ι).erase k = {a, b} := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hi => (hAll i).elim Or.inl (fun h => Or.inr (h.resolve_right hi)),
      fun h => h.elim (fun hi => hi ▸ hak) (fun hi => hi ▸ hbk)⟩
  rw [assignedFragmentCoulombField, hLabels, Finset.sum_pair hab,
    assignedFragmentCrossCoulomb_comm m Y ν σ x k a,
    assignedFragmentCrossCoulomb_comm m Y ν σ x k b]

end Isomerization
