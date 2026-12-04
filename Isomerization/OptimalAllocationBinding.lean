import Isomerization.Dissociation
import Isomerization.FragmentMonotonicity
import Isomerization.CoulombGroundState

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Remove one electron from an occupied entry of an allocation. -/
def ElectronAllocation.removeAt {n : ℕ} (q : ElectronAllocation ι n) (a : ι)
    (ha : 0 < q.val a) : ElectronAllocation ι (n - 1) := by
  classical
  refine ⟨Function.update q.val a (q.val a - 1), ?_⟩
  rw [Finset.sum_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
  have hs := Finset.sum_erase_add Finset.univ q.val (Finset.mem_univ a)
  rw [q.property] at hs
  omega

@[simp]
theorem ElectronAllocation.removeAt_self {n : ℕ} (q : ElectronAllocation ι n) (a : ι)
    (ha : 0 < q.val a) : (q.removeAt a ha).val a = q.val a - 1 := by
  classical
  simp [ElectronAllocation.removeAt]

@[simp]
theorem ElectronAllocation.removeAt_apply_ne {n : ℕ} (q : ElectronAllocation ι n) {a b : ι}
    (ha : 0 < q.val a) (hb : b ≠ a) : (q.removeAt a ha).val b = q.val b := by
  classical
  simp [ElectronAllocation.removeAt, hb]

private theorem allocationEnergy_removeAt (energy : ι → ℕ → ℝ)
    {n : ℕ} (q : ElectronAllocation ι n) (a : ι) (ha : 0 < q.val a) :
    (∑ b, energy b ((q.removeAt a ha).val b)) =
      (∑ b, energy b (q.val b)) + (energy a (q.val a - 1) - energy a (q.val a)) := by
  classical
  let F (b : ι) := energy b (q.val b)
  have hf : (fun b => energy b ((q.removeAt a ha).val b)) = Function.update F a (energy a (q.val a - 1)) := by
    funext b
    by_cases h : b = a
    · subst b
      simp
    · simp [F, h]
  rw [hf, Finset.sum_update_of_mem (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
  have hs := Finset.sum_erase_add Finset.univ F (Finset.mem_univ a)
  change _ = (∑ b, F b) + (energy a (q.val a - 1) - F a)
  linarith only [hs]

/-- In a minimizing allocation the cost of removing an occupied electron
from any one fragment is at least the global adjacent threshold gap. -/
theorem dissociationThreshold_gap_le_occupiedBinding (energy : ι → ℕ → ℝ)
    {n : ℕ} (q : ElectronAllocation ι n)
    (hmin : (∑ a, energy a (q.val a)) = dissociationThreshold energy n)
    (a : ι) (ha : 0 < q.val a) :
    dissociationThreshold energy (n - 1) - dissociationThreshold energy n ≤
      energy a (q.val a - 1) - energy a (q.val a) := by
  have h := dissociationThreshold_le_allocation energy (n - 1) (q.removeAt a ha)
  rw [allocationEnergy_removeAt energy q a ha, hmin] at h
  linarith only [h]

/-- Every occupied fragment of an optimal allocation binds its last
electron whenever the adjacent dissociation thresholds have a strict gap. -/
theorem fragmentThreshold_gap_le_occupiedBinding (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {n : ℕ} (q : ElectronAllocation ι n)
    (hmin : (∑ a, fragmentGroundEnergy (m a) (Y a) (q.val a)) = fragmentThreshold m Y n)
    (a : ι) (ha : 0 < q.val a) :
    fragmentThreshold m Y (n - 1) - fragmentThreshold m Y n ≤
      fragmentGroundEnergy (m a) (Y a) (q.val a - 1) - fragmentGroundEnergy (m a) (Y a) (q.val a) :=
  dissociationThreshold_gap_le_occupiedBinding (fun a k => fragmentGroundEnergy (m a) (Y a) k) q hmin a ha

theorem fragmentGroundEnergy_occupied_binding_of_minAllocation (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {n : ℕ} (q : ElectronAllocation ι n)
    (hmin : (∑ a, fragmentGroundEnergy (m a) (Y a) (q.val a)) = fragmentThreshold m Y n)
    (hgap : fragmentThreshold m Y n < fragmentThreshold m Y (n - 1)) (a : ι) (ha : 0 < q.val a) :
    fragmentGroundEnergy (m a) (Y a) (q.val a) < fragmentGroundEnergy (m a) (Y a) (q.val a - 1) :=
  sub_pos.mp ((sub_pos.mpr hgap).trans_le (fragmentThreshold_gap_le_occupiedBinding m Y q hmin a ha))

/-- On compact internal geometries the isolated atoms and fragments in every
minimizing allocation have a common positive gap to every lower occupation. -/
theorem fragmentThreshold_uniform_occupied_binding_on_compact [Nonempty ι] (m : ι → Molecule)
    {K : Set (∀ a, Configuration (m a))} (hK : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 0 < n) (hnZ : n ≤ ∑ a, (m a).electrons) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ∈ K, ∀ q : ElectronAllocation ι n,
      (∑ a, fragmentGroundEnergy (m a) (Y a) (q.val a)) = fragmentThreshold m Y n →
      ∀ a j, j < q.val a → δ ≤
        fragmentGroundEnergy (m a) (Y a) j - fragmentGroundEnergy (m a) (Y a) (q.val a) := by
  have hprev : n - 1 < ∑ a, (m a).electrons := by omega
  obtain ⟨δ, hδ, hg⟩ := fragmentThreshold_uniform_gap m hK hne hprev
  refine ⟨δ, hδ, fun Y hY q hmin a j hj => ?_⟩
  have hg' := hg Y hY
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hg'
  have ha : 0 < q.val a := Nat.zero_le j |>.trans_lt hj
  have hlocal := fragmentThreshold_gap_le_occupiedBinding m Y q hmin a ha
  have hmono : fragmentGroundEnergy (m a) (Y a) (q.val a - 1) ≤ fragmentGroundEnergy (m a) (Y a) j :=
    fragmentGroundEnergy_antitone (m a) (Y a) (Nat.le_sub_one_of_lt hj)
  exact hg'.trans (hlocal.trans (sub_le_sub_right hmono _))

/-- A minimizing allocation through total neutrality binds the last electron
of each occupied entry, including entries above the local nuclear charge. -/
theorem fragmentGroundEnergy_occupied_binding_of_optimalAllocation [Nonempty ι] (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {n : ℕ} (hnZ : n ≤ ∑ a, (m a).electrons)
    (q : ElectronAllocation ι n)
    (hmin : (∑ a, fragmentGroundEnergy (m a) (Y a) (q.val a)) = fragmentThreshold m Y n)
    (a : ι) (ha : 0 < q.val a) :
    fragmentGroundEnergy (m a) (Y a) (q.val a) < fragmentGroundEnergy (m a) (Y a) (q.val a - 1) := by
  have hcount : q.val a ≤ n :=
    (Finset.single_le_sum (fun b _ => Nat.zero_le (q.val b)) (Finset.mem_univ a)).trans_eq q.property
  have hn : 0 < n := ha.trans_le hcount
  have hprev : n - 1 < ∑ a, (m a).electrons := by omega
  have hgap := fragmentThreshold_succ_lt m Y hprev
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hgap
  exact fragmentGroundEnergy_occupied_binding_of_minAllocation m Y q hmin hgap a ha

/-- Every fragment occupation in a minimizing allocation through total
neutrality has a normalized eigenvector at its physical ground energy. -/
theorem exists_optimalAllocation_groundEigen [Nonempty ι] (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {n : ℕ} (hnZ : n ≤ ∑ a, (m a).electrons)
    (q : ElectronAllocation ι n)
    (hmin : (∑ a, fragmentGroundEnergy (m a) (Y a) (q.val a)) = fragmentThreshold m Y n) :
    ∃ f : ∀ a, FermionHilbertL2 (q.val a), ∀ a, ‖f a‖ = 1 ∧
      (f a, (fragmentGroundEnergy (m a) (Y a) (q.val a) : ℂ) • f a) ∈
        (coulombHamiltonian (m a) (Y a) (q.val a)).graph := by
  have hex (a : ι) := coulombHamiltonian_groundEigen_of_binding (m a) (Y a)
    (fragmentGroundEnergy_occupied_binding_of_optimalAllocation m Y hnZ q hmin a)
  choose f hf using hex
  exact ⟨f, hf⟩

end Isomerization
