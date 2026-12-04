import Isomerization.ClusterProductPermutation
import Isomerization.FermionDensity

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Each electron of one cluster lies in its assigned spatial region. -/
def clusterProductRegion (S : Finset (Fin n)) (A B : Set Spatial) : Set (Positions n) :=
  {x | (∀ i ∈ S, x i ∈ A) ∧ (∀ i ∉ S, x i ∈ B)}

theorem isClosed_clusterProductRegion (S : Finset (Fin n)) {A B : Set Spatial}
    (hA : IsClosed A) (hB : IsClosed B) : IsClosed (clusterProductRegion S A B) := by
  have h : clusterProductRegion S A B =
      (⋂ i : Fin n, ⋂ _ : i ∈ S, (fun x : Positions n => x i) ⁻¹' A) ∩
        (⋂ i : Fin n, ⋂ _ : i ∉ S, (fun x : Positions n => x i) ⁻¹' B) := by
    ext x
    simp only [clusterProductRegion, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ => hA.preimage (continuous_apply i)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => hB.preimage (continuous_apply i))

theorem clusterProductRegion_disjoint {S T : Finset (Fin n)} {A B : Set Spatial}
    (hST : S ≠ T) (hAB : Disjoint A B) :
    Disjoint (clusterProductRegion S A B) (clusterProductRegion T A B) := by
  rw [Set.disjoint_left] at hAB ⊢
  intro x hx hy
  apply hST
  ext i
  constructor
  · intro hi
    by_contra hj
    exact hAB (hx.1 i hi) (hy.2 i hj)
  · intro hi
    by_contra hj
    exact hAB (hy.1 i hi) (hx.2 i hj)

theorem clusterProduct_mem_region {S : Finset (Fin n)} {ψ : Spinor S.card}
    {u : Spinor (n - S.card)} {A B : Set Spatial}
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (hu : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B)
    {s : Spins n} {x : Positions n} (hx : clusterProduct S ψ u s x ≠ 0) :
    x ∈ clusterProductRegion S A B := by
  unfold clusterProduct at hx
  have hleft : ψ (electronicClusterSpinSplit S s).1 (electronicClusterFinSplit S x).1 ≠ 0 :=
    fun hz => hx (by rw [hz, zero_mul])
  have hright : u (electronicClusterSpinSplit S s).2 (electronicClusterFinSplit S x).2 ≠ 0 :=
    fun hz => hx (by rw [hz, mul_zero])
  constructor
  · intro i hi
    simpa only [electronicClusterFinSplit_left] using
      hψ _ _ hleft (clusterInsideIndex S ⟨i, hi⟩)
  · intro i hi
    simpa only [electronicClusterFinSplit_right] using
      hu _ _ hright (clusterOutsideIndex S ⟨i, hi⟩)

theorem mem_map_perm_iff (S : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ S.map p.toEmbedding ↔ p.symm i ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hj
  · intro hj
    exact ⟨p.symm i, hj, p.apply_symm_apply i⟩

/-- Signed variants of a cluster product agree on an assignment class. -/
theorem signed_clusterProduct_eq_of_map_eq (S : Finset (Fin n)) {ψ : Spinor S.card}
    {u : Spinor (n - S.card)} (hψ : antisymmetric ψ) (hu : antisymmetric u)
    (p q : Equiv.Perm (Fin n)) (hpq : S.map p.toEmbedding = S.map q.toEmbedding)
    (s : Spins n) (x : Positions n) :
    ((p.sign : ℤ) : ℂ) * clusterProduct S ψ u (s ∘ p) (x ∘ p) =
      ((q.sign : ℤ) : ℂ) * clusterProduct S ψ u (s ∘ q) (x ∘ q) := by
  let r : Equiv.Perm (Fin n) := p.symm * q
  have hpqr : p * r = q := by
    change p * (p⁻¹ * q) = q
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hr (i : Fin n) : r i ∈ S ↔ i ∈ S := by
    change p.symm (q i) ∈ S ↔ i ∈ S
    rw [← mem_map_perm_iff S p, hpq, mem_map_perm_iff S q, Equiv.symm_apply_apply]
  have he := clusterProduct_perm S hψ hu r hr (s ∘ p) (x ∘ p)
  change clusterProduct S ψ u (s ∘ ⇑(p * r)) (x ∘ ⇑(p * r)) = _ at he
  rw [hpqr] at he
  have hsign : ((q.sign : ℤ) : ℂ) = ((p.sign : ℤ) : ℂ) * ((r.sign : ℤ) : ℂ) := by
    rw [← hpqr, map_mul]
    simp
  have hsq : ((r.sign : ℤ) : ℂ) * ((r.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or r.sign with h | h <;> simp [h]
  symm
  calc
    _ = (((p.sign : ℤ) : ℂ) * ((r.sign : ℤ) : ℂ)) *
        (((r.sign : ℤ) : ℂ) * clusterProduct S ψ u (s ∘ p) (x ∘ p)) := by rw [he, hsign]
    _ = ((p.sign : ℤ) : ℂ) * (((r.sign : ℤ) : ℂ) * ((r.sign : ℤ) : ℂ)) *
        clusterProduct S ψ u (s ∘ p) (x ∘ p) := by ring
    _ = _ := by rw [hsq, mul_one]

theorem clusterProduct_permuted_mem_region {S : Finset (Fin n)} {ψ : Spinor S.card}
    {u : Spinor (n - S.card)} {A B : Set Spatial}
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (hu : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) (p : Equiv.Perm (Fin n))
    {s : Spins n} {x : Positions n} (hx : clusterProduct S ψ u (s ∘ p) (x ∘ p) ≠ 0) :
    x ∈ clusterProductRegion (S.map p.toEmbedding) A B := by
  have h := clusterProduct_mem_region hψ hu hx
  constructor
  · intro i hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      h.1 (p.symm i) ((mem_map_perm_iff S p i).mp hi)
  · intro i hi
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      h.2 (p.symm i) (fun hz => hi ((mem_map_perm_iff S p i).mpr hz))

/-- The closure of the support still respects the permuted cluster assignment. -/
theorem tsupport_signed_clusterProduct_subset {S : Finset (Fin n)} {ψ : Spinor S.card}
    {u : Spinor (n - S.card)} {A B : Set Spatial} (hA : IsClosed A) (hB : IsClosed B)
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (hu : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) (p : Equiv.Perm (Fin n)) (s : Spins n) :
    tsupport (fun x => ((p.sign : ℤ) : ℂ) * clusterProduct S ψ u (s ∘ p) (x ∘ p)) ⊆
      clusterProductRegion (S.map p.toEmbedding) A B := by
  apply closure_minimal _ (isClosed_clusterProductRegion _ hA hB)
  intro x hx
  apply clusterProduct_permuted_mem_region hψ hu p (s := s) (x := x)
  intro hz
  apply hx
  change ((p.sign : ℤ) : ℂ) * clusterProduct S ψ u (s ∘ p) (x ∘ p) = 0
  rw [hz, mul_zero]

/-- A nonzero antisymmetrized product supplies a bijection of the electron
labels under which both factors are nonzero. -/
theorem signedPermutationSum_clusterProduct_nonzero_factors {S : Finset (Fin n)}
    {ψ : Spinor S.card} {u : Spinor (n - S.card)} {s : Spins n} {x : Positions n}
    (hx : signedPermutationSum (clusterProduct S ψ u) s x ≠ 0) :
    ∃ e : (Fin S.card ⊕ Fin (n - S.card)) ≃ Fin n,
      ψ (fun i => s (e (Sum.inl i))) (fun i => x (e (Sum.inl i))) ≠ 0 ∧
      u (fun i => s (e (Sum.inr i))) (fun i => x (e (Sum.inr i))) ≠ 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin n), clusterProduct S ψ u (s ∘ p) (x ∘ p) ≠ 0 := by
    classical
    by_contra! hz
    apply hx
    unfold signedPermutationSum
    exact Finset.sum_eq_zero fun p _ => by rw [hz p, mul_zero]
  let e := ((clusterInsideIndex S).symm.sumCongr (clusterOutsideIndex S).symm).trans
    ((Equiv.sumCompl (fun i : Fin n => i ∈ S)).trans p)
  have hxL : (electronicClusterFinSplit S (x ∘ p)).1 = fun i => x (e (Sum.inl i)) := by
    funext i
    have h := electronicClusterFinSplit_left S (x ∘ p) ((clusterInsideIndex S).symm i)
    simpa only [Equiv.apply_symm_apply] using h
  have hxR : (electronicClusterFinSplit S (x ∘ p)).2 = fun i => x (e (Sum.inr i)) := by
    funext i
    have h := electronicClusterFinSplit_right S (x ∘ p) ((clusterOutsideIndex S).symm i)
    simpa only [Equiv.apply_symm_apply] using h
  rw [clusterProduct, hxL, hxR] at hp
  change ψ (fun i => s (e (Sum.inl i))) (fun i => x (e (Sum.inl i))) *
    u (fun i => s (e (Sum.inr i))) (fun i => x (e (Sum.inr i))) ≠ 0 at hp
  exact ⟨e, fun hz => hp (by rw [hz, zero_mul]), fun hz => hp (by rw [hz, mul_zero])⟩

theorem splitSpinor_nonzero_mem_union {k l : ℕ} {ψ : Spinor k} {u : Spinor l} {A B : Set Spatial}
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (hu : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) {s : Spins n} {x : Positions n}
    (e : (Fin k ⊕ Fin l) ≃ Fin n)
    (hleft : ψ (fun i => s (e (Sum.inl i))) (fun i => x (e (Sum.inl i))) ≠ 0)
    (hright : u (fun i => s (e (Sum.inr i))) (fun i => x (e (Sum.inr i))) ≠ 0) :
    ∀ i, x i ∈ A ∪ B := by
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl k => exact Or.inl (hψ _ _ hleft k)
  | inr l => exact Or.inr (hu _ _ hright l)

theorem signedPermutationSum_clusterProduct_support_union {S : Finset (Fin n)}
    {ψ : Spinor S.card} {u : Spinor (n - S.card)} {A B : Set Spatial}
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A)
    (hu : ∀ s x, u s x ≠ 0 → ∀ i, x i ∈ B) {s : Spins n} {x : Positions n}
    (hx : signedPermutationSum (clusterProduct S ψ u) s x ≠ 0) : ∀ i, x i ∈ A ∪ B := by
  obtain ⟨e, hleft, hright⟩ := signedPermutationSum_clusterProduct_nonzero_factors hx
  exact splitSpinor_nonzero_mem_union hψ hu e hleft hright

end Isomerization
