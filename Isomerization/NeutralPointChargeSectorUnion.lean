import Isomerization.NeutralPointChargeSectorConnectivity

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Pairwise intersection of negative neutral sectors makes the union of
any nonempty family of such sectors path connected. -/
theorem isPathConnected_iUnion_negativePointChargeSector
    {ι κ : Type*} [Fintype ι] [Nonempty κ] (q : κ → ι → ℝ)
    (hSum : ∀ k, ∑ i, q k i = 0) (hQ : ∀ k, q k ≠ 0) :
    IsPathConnected (⋃ k, negativePointChargeSector (q k)) := by
  classical
  let k₀ : κ := Classical.choice inferInstance
  obtain ⟨x₀, hx₀⟩ := negativePointChargeSector_nonempty (q k₀) (hSum k₀) (hQ k₀)
  refine isPathConnected_iff.mpr ⟨⟨x₀, mem_iUnion.mpr ⟨k₀, hx₀⟩⟩, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  obtain ⟨z, hza, hzb⟩ :=
    negativePointChargeSector_inter_nonempty (q a) (q b) (hSum a) (hSum b) (hQ a) (hQ b)
  have hXZ := (isPathConnected_negativePointChargeSector (q a) (hSum a) (hQ a)).joinedIn x ha z hza
  have hZY := (isPathConnected_negativePointChargeSector (q b) (hSum b) (hQ b)).joinedIn z hzb y hb
  exact (hXZ.mono (subset_iUnion (fun k => negativePointChargeSector (q k)) a)).trans
    (hZY.mono (subset_iUnion (fun k => negativePointChargeSector (q k)) b))

end Isomerization
