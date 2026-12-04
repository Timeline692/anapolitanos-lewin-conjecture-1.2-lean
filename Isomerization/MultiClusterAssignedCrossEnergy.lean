import Isomerization.ClusterCrossPotential
import Isomerization.MultiClusterIonicFieldChange

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

open private assignedFragmentCoulombField_eq_compl from Isomerization.MultiClusterIonicFieldChange in
open private crossLabelSum from Isomerization.ClusterCrossPotential in
set_option maxHeartbeats 5000000 in
/-- The literal cross-cluster Coulomb potential equals half the sum of
all oriented signed fragment pairs. The factor handles both orientations
of each unordered nuclear or electronic particle pair. -/
theorem assignedClusterCrossPotential_eq_orientedFragmentSum
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (x : Positions n) :
    assignedClusterCrossPotential m Y ν σ x =
      (∑ a, ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b) / 2 := by
  let P := Fin m.nuclei ⊕ Fin n
  let label (i : P) := i.elim ν σ
  let f (i j : P) := moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
    invDistance (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x)
  let g (i : P) := ∑ j : P, if label i ≠ label j then f i j else 0
  have hParticle : (∑ a, assignedFragmentCoulombField m Y ν σ x a) = ∑ i, g i := by
    calc
      _ = ∑ a : ι, ∑ i ∈ assignedCoulombParticleIndices m ν σ a, g i := by
        apply Finset.sum_congr rfl
        intro a _
        rw [assignedFragmentCoulombField_eq_compl]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : label i = a := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
        change (∑ j ∈ (assignedCoulombParticleIndices m ν σ a)ᶜ, f i j) = g i
        dsimp only [g]
        rw [hia]
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp [label, ne_comm]) fun _ _ => rfl
      _ = ∑ i, g i := by
        have hSum := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ : Finset ι) label g
        calc
          _ = ∑ a : ι, ∑ i ∈ Finset.univ with label i = a, g i :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr (by ext i; simp [label]) fun _ _ => rfl
          _ = _ := by simpa using hSum
  let N := crossLabelSum ν ν (fun i j => (m.charge i : ℝ) * m.charge j * invDistance (Y.val i) (Y.val j))
  let E := crossLabelSum σ σ (fun i j => invDistance (x i) (x j))
  let X := crossLabelSum σ ν (fun i j => (m.charge j : ℝ) * invDistance (x i) (Y.val j))
  have hMixed₁ :
      (∑ i : Fin m.nuclei, ∑ j : Fin n, if ν i ≠ σ j then f (.inl i) (.inr j) else 0) = -X := by
    rw [Finset.sum_comm]
    unfold X crossLabelSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : ν i = σ j
    · simp [h]
    · simp only [if_pos h, if_pos (Ne.symm h), f, moleculeCoulombParticleCharge,
        moleculeCoulombPosition, Sum.elim_inl, Sum.elim_inr, mul_neg_one, neg_mul,
        invDistance, dist_comm (Y.val i) (x j)]
  have hMixed₂ :
      (∑ i : Fin n, ∑ j : Fin m.nuclei, if σ i ≠ ν j then f (.inr i) (.inl j) else 0) = -X := by
    unfold X crossLabelSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : σ i = ν j
    · simp [h]
    · simp only [if_pos h, f, moleculeCoulombParticleCharge, moleculeCoulombPosition,
        Sum.elim_inl, Sum.elim_inr, neg_mul, one_mul]
  have hTotal : (∑ i, g i) = N + -X + (-X + E) := by
    change (∑ i : Fin m.nuclei ⊕ Fin n, ∑ j : Fin m.nuclei ⊕ Fin n,
      if i.elim ν σ ≠ j.elim ν σ then f i j else 0) = _
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
    rw [hMixed₁, hMixed₂]
    simp only [N, E, crossLabelSum, f, moleculeCoulombParticleCharge, moleculeCoulombPosition,
      Sum.elim_inl, Sum.elim_inr, neg_mul, neg_neg, one_mul]
    congr 2 <;> exact Finset.sum_congr rfl
      (fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl)
  change E / 2 + N / 2 - X = (∑ a, assignedFragmentCoulombField m Y ν σ x a) / 2
  rw [hParticle, hTotal]
  ring

/-- On each physical assignment cell, the sector's cross density
therefore uses the same literal oriented signed fragment sum. -/
theorem clusterSectorCrossPotential_eq_orientedFragmentSum
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) :
    clusterSectorCrossPotential m Y ν R c q x =
      (∑ a, ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b) / 2 := by
  rw [clusterSectorCrossPotential_eq_assigned m Y ν R c q hsep σ hσ hx,
    assignedClusterCrossPotential_eq_orientedFragmentSum]

end Isomerization
