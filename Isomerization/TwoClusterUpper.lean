import Isomerization.ClusterProductTrial
import Isomerization.ClusterProductEnergy

open Set

noncomputable section

namespace Isomerization

/-- The separated two-cluster trial has the Coulomb upper bound and retains
the nonzero factors on a bijective partition of the electron labels. -/
theorem exists_twoCluster_trial_energy_le_with_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {n k l : ℕ} (hkl : k + l = n)
    {ψ : Spinor k} {u : Spinor l} (hψ : testState ψ) (hu : testState u)
    {A B : Set Spatial} (hA : IsClosed A) (hB : IsClosed B) {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hsep : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (huB : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) :
    ∃ v : Spinor n, testState v ∧
      fragmentEnergyForm m Y n v ≤
        fragmentEnergyForm (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) k ψ +
        fragmentEnergyForm (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) l u +
        ((k : ℝ) * l + ((nuclearFragment m ν false).electrons : ℝ) *
          (nuclearFragment m ν true).electrons) / d ∧
      ∀ s x, v s x ≠ 0 → ∃ e : (Fin k ⊕ Fin l) ≃ Fin n,
        ψ (fun i => s (e (Sum.inl i))) (fun i => x (e (Sum.inl i))) ≠ 0 ∧
        u (fun i => s (e (Sum.inr i))) (fun i => x (e (Sum.inr i))) ≠ 0 := by
  classical
  have hk : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using (show k ≤ n by omega)
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hk
  have hl : n - S.card = l := by omega
  subst k
  subst l
  have hab : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    have he := hsep x hx x hy
    rw [dist_self] at he
    exact (not_le_of_gt hd) he
  obtain ⟨v, hv, he, hs⟩ := exists_clusterProduct_trial_energy_eq_with_assignment m Y S
    hψ hu hA hB hab hψA huB
  have hle := fragmentEnergyForm_clusterProduct_le m Y ν S ψ u hψ.2.1 hu.2.1
    hψ.2.2 hu.2.2 hd hN hsep hψA huB
  exact ⟨v, hv, he.le.trans hle, hs⟩

/-- The two cluster trial can be chosen antisymmetric, normalized, and supported
in the union of the cluster regions, with the Coulomb separation error. -/
theorem exists_twoCluster_trial_energy_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {n k l : ℕ} (hkl : k + l = n)
    {ψ : Spinor k} {u : Spinor l} (hψ : testState ψ) (hu : testState u)
    {A B : Set Spatial} (hA : IsClosed A) (hB : IsClosed B) {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hsep : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (huB : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) :
    ∃ v : Spinor n, testState v ∧
      fragmentEnergyForm m Y n v ≤
        fragmentEnergyForm (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) k ψ +
        fragmentEnergyForm (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) l u +
        ((k : ℝ) * l + ((nuclearFragment m ν false).electrons : ℝ) *
          (nuclearFragment m ν true).electrons) / d ∧
      ∀ s x, v s x ≠ 0 → ∀ i, x i ∈ A ∪ B := by
  obtain ⟨v, hv, he, hs⟩ := exists_twoCluster_trial_energy_le_with_assignment m Y ν hkl
    hψ hu hA hB hd hN hsep hψA huB
  refine ⟨v, hv, he, fun s x hx => ?_⟩
  obtain ⟨e, hleft, hright⟩ := hs s x hx
  exact splitSpinor_nonzero_mem_union hψA huB e hleft hright

end Isomerization
