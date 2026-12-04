import Isomerization.ClusterProductSupport
import Isomerization.DisjointSectorEnergy

open Set

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- A separated cluster product has a normalized fermionic trial with the
same energy. Every nonzero value comes from nonzero values of the two factors
on disjoint groups of electron labels. -/
theorem exists_clusterProduct_trial_energy_eq_with_assignment (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) {ψ : Spinor S.card} {u : Spinor (n - S.card)}
    (hψ : testState ψ) (hu : testState u) {A B : Set Spatial}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (huB : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) :
    ∃ v : Spinor n, testState v ∧
      fragmentEnergyForm m Y n v = fragmentEnergyForm m Y n (clusterProduct S ψ u) ∧
      ∀ s x, v s x ≠ 0 → ∃ e : (Fin S.card ⊕ Fin (n - S.card)) ≃ Fin n,
        ψ (fun i => s (e (Sum.inl i))) (fun i => x (e (Sum.inl i))) ≠ 0 ∧
        u (fun i => s (e (Sum.inr i))) (fun i => x (e (Sum.inr i))) ≠ 0 := by
  classical
  let κ := {T : Finset (Fin n) // ∃ p : Equiv.Perm (Fin n), T = S.map p.toEmbedding}
  letI : Fintype κ := Fintype.ofFinite κ
  let label (p : Equiv.Perm (Fin n)) : κ := ⟨S.map p.toEmbedding, ⟨p, rfl⟩⟩
  let rep (a : κ) : Equiv.Perm (Fin n) := Classical.choose a.property
  have hrep (a : κ) : S.map (rep a).toEmbedding = a.val :=
    (Classical.choose_spec a.property).symm
  let w := clusterProduct S ψ u
  have hm : mass w = 1 := by
    change mass (clusterProduct S ψ u) = 1
    rw [mass_clusterProduct, hψ.2.2, hu.2.2, mul_one]
  have hclass (p : Equiv.Perm (Fin n)) :
      signedPermutedSpinor p w = signedPermutedSpinor (rep (label p)) w := by
    funext s x
    exact signed_clusterProduct_eq_of_map_eq S hψ.1 hu.1 p (rep (label p))
      (hrep (label p)).symm s x
  have hdisj (a b : κ) (hab : a ≠ b) (s : Spins n) :
      Disjoint (tsupport (signedPermutedSpinor (rep a) w s))
        (tsupport (signedPermutedSpinor (rep b) w s)) := by
    have hne : S.map (rep a).toEmbedding ≠ S.map (rep b).toEmbedding := by
      intro he
      exact hab (Subtype.ext ((hrep a).symm.trans (he.trans (hrep b))))
    exact (clusterProductRegion_disjoint hne hAB).mono
      (tsupport_signed_clusterProduct_subset hA hB hψA huB (rep a) s)
      (tsupport_signed_clusterProduct_subset hA hB hψA huB (rep b) s)
  obtain ⟨d, _, hv, he⟩ := exists_disjointSector_trial_energy_eq m Y w
    (clusterProduct_smooth_compact S hψ.2.1 hu.2.1) hm label rep hclass hdisj
  refine ⟨_, hv, he, fun s x hx => ?_⟩
  have hs : signedPermutationSum w s x ≠ 0 := fun hz => hx (by
    rw [hz, mul_zero])
  exact signedPermutationSum_clusterProduct_nonzero_factors hs

/-- A separated cluster product has a normalized fermionic trial with the
same energy and with all electrons in the union of the two regions. -/
theorem exists_clusterProduct_trial_energy_eq (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) {ψ : Spinor S.card} {u : Spinor (n - S.card)}
    (hψ : testState ψ) (hu : testState u) {A B : Set Spatial}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hψA : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (huB : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) :
    ∃ v : Spinor n, testState v ∧
      fragmentEnergyForm m Y n v = fragmentEnergyForm m Y n (clusterProduct S ψ u) ∧
      ∀ s x, v s x ≠ 0 → ∀ i, x i ∈ A ∪ B := by
  obtain ⟨v, hv, he, hs⟩ := exists_clusterProduct_trial_energy_eq_with_assignment m Y S
    hψ hu hA hB hAB hψA huB
  refine ⟨v, hv, he, fun s x hx => ?_⟩
  obtain ⟨e, hleft, hright⟩ := hs s x hx
  exact splitSpinor_nonzero_mem_union hψA huB e hleft hright

end Isomerization
