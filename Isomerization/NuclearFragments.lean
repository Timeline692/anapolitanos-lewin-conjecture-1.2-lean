import Isomerization.CoulombLowerBound
import Mathlib.Data.Finset.Sort

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*}

/-- The original nuclear labels assigned to a particular fragment. -/
def nuclearFragmentIndices (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) :
    Finset (Fin m.nuclei) := by
  classical
  exact Finset.univ.filter (fun i => label i = a)

@[simp]
theorem mem_nuclearFragmentIndices (m : Molecule) (label : Fin m.nuclei → ι) (a : ι)
    (i : Fin m.nuclei) : i ∈ nuclearFragmentIndices m label a ↔ label i = a := by
  classical
  simp [nuclearFragmentIndices]

/-- Enumerate the nuclear labels of a fragment in increasing order. -/
def nuclearFragmentEmbedding (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) :
    Fin (nuclearFragmentIndices m label a).card ↪o Fin m.nuclei :=
  (nuclearFragmentIndices m label a).orderEmbOfFin rfl

@[simp]
theorem nuclearFragmentEmbedding_label (m : Molecule) (label : Fin m.nuclei → ι) (a : ι)
    (i : Fin (nuclearFragmentIndices m label a).card) :
    label (nuclearFragmentEmbedding m label a i) = a :=
  (mem_nuclearFragmentIndices m label a _).mp
    (Finset.orderEmbOfFin_mem (nuclearFragmentIndices m label a) rfl i)

/-- The molecule formed by the nuclei carrying one fragment label. -/
def nuclearFragment (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) : Molecule where
  nuclei := (nuclearFragmentIndices m label a).card
  charge i := m.charge (nuclearFragmentEmbedding m label a i)
  positive i := m.positive (nuclearFragmentEmbedding m label a i)

/-- Restrict a collision-free nuclear configuration to one fragment. -/
def nuclearFragmentConfiguration (m : Molecule) (Y : Configuration m)
    (label : Fin m.nuclei → ι) (a : ι) : Configuration (nuclearFragment m label a) :=
  ⟨fun i => Y.val (nuclearFragmentEmbedding m label a i),
    Y.property.comp (nuclearFragmentEmbedding m label a).injective⟩

@[simp]
theorem nuclearFragment_charge (m : Molecule) (label : Fin m.nuclei → ι) (a : ι)
    (i : Fin (nuclearFragment m label a).nuclei) :
    (nuclearFragment m label a).charge i = m.charge (nuclearFragmentEmbedding m label a i) := rfl

@[simp]
theorem nuclearFragmentConfiguration_apply (m : Molecule) (Y : Configuration m)
    (label : Fin m.nuclei → ι) (a : ι) (i : Fin (nuclearFragment m label a).nuclei) :
    (nuclearFragmentConfiguration m Y label a).val i = Y.val (nuclearFragmentEmbedding m label a i) :=
  rfl

/-- Reindex a sum on the fragment by the original nuclear labels. -/
theorem sum_nuclearFragment_embedding {A : Type*} [AddCommMonoid A]
    (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) (f : Fin m.nuclei → A) :
    (∑ i : Fin (nuclearFragment m label a).nuclei, f (nuclearFragmentEmbedding m label a i)) =
      ∑ i ∈ nuclearFragmentIndices m label a, f i := by
  rw [← Finset.sum_coe_sort (nuclearFragmentIndices m label a) f]
  exact Equiv.sum_comp ((nuclearFragmentIndices m label a).orderIsoOfFin rfl).toEquiv
    (fun i => f i)

theorem nuclearFragment_electrons_eq (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) :
    (nuclearFragment m label a).electrons = ∑ i ∈ nuclearFragmentIndices m label a, m.charge i :=
  sum_nuclearFragment_embedding m label a m.charge

/-- Forming the fragments preserves the total nuclear charge. -/
theorem sum_nuclearFragment_electrons [Fintype ι] (m : Molecule) (label : Fin m.nuclei → ι) :
    (∑ a, (nuclearFragment m label a).electrons) = m.electrons := by
  classical
  simp_rw [nuclearFragment_electrons_eq, nuclearFragmentIndices, Molecule.electrons]
  exact Finset.sum_fiberwise Finset.univ label m.charge

private def nuclearPairRepulsion (m : Molecule) (Y : Configuration m) (i j : Fin m.nuclei) : ℝ :=
  if i < j then (m.charge i : ℝ) * m.charge j * invDistance (Y.val i) (Y.val j) else 0

private theorem nuclearPairRepulsion_nonneg (m : Molecule) (Y : Configuration m)
    (i j : Fin m.nuclei) : 0 ≤ nuclearPairRepulsion m Y i j := by
  unfold nuclearPairRepulsion
  split
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (inv_nonneg.mpr dist_nonneg)
  · exact le_rfl

private theorem nuclearFragment_nuclearRepulsion_eq (m : Molecule) (Y : Configuration m)
    (label : Fin m.nuclei → ι) (a : ι) :
    nuclearRepulsion (nuclearFragment m label a) (nuclearFragmentConfiguration m Y label a) =
      ∑ i ∈ nuclearFragmentIndices m label a, ∑ j ∈ nuclearFragmentIndices m label a,
        nuclearPairRepulsion m Y i j := by
  let e := nuclearFragmentEmbedding m label a
  calc
    _ = ∑ i : Fin (nuclearFragment m label a).nuclei, ∑ j : Fin (nuclearFragment m label a).nuclei,
        nuclearPairRepulsion m Y (e i) (e j) := by
      unfold nuclearRepulsion repulsionSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hlt : e i < e j ↔ i < j := e.lt_iff_lt
      simp only [nuclearPairRepulsion, hlt, nuclearFragment_charge, nuclearFragmentConfiguration_apply, e]
    _ = _ := by
      dsimp [e]
      simp_rw [sum_nuclearFragment_embedding m label a]
      exact sum_nuclearFragment_embedding m label a (fun i =>
        ∑ j ∈ nuclearFragmentIndices m label a, nuclearPairRepulsion m Y i j)

/-- Intrafragment nuclear repulsion is bounded by the total repulsion. -/
theorem sum_nuclearFragment_nuclearRepulsion_le [Fintype ι] (m : Molecule) (Y : Configuration m)
    (label : Fin m.nuclei → ι) :
    (∑ a, nuclearRepulsion (nuclearFragment m label a) (nuclearFragmentConfiguration m Y label a)) ≤
      nuclearRepulsion m Y := by
  classical
  simp_rw [nuclearFragment_nuclearRepulsion_eq]
  calc
    _ ≤ ∑ a, ∑ i ∈ nuclearFragmentIndices m label a, ∑ j, nuclearPairRepulsion m Y i j := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun i _ => ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => nuclearPairRepulsion_nonneg m Y i j)
    _ = _ := Finset.sum_fiberwise Finset.univ label (fun i => ∑ j, nuclearPairRepulsion m Y i j)

end Isomerization
