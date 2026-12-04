import Isomerization.ClusterProduct

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Restrict a cluster-preserving permutation to the inside labels. -/
def clusterPermInside (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) : Equiv.Perm (Fin S.card) :=
  (clusterInsideIndex S).permCongr (p.subtypePerm hp)

/-- Restrict a cluster-preserving permutation to the outside labels. -/
def clusterPermOutside (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) : Equiv.Perm (Fin (n - S.card)) :=
  (clusterOutsideIndex S).permCongr (p.subtypePerm fun i => not_congr (hp i))

theorem clusterPermInside_apply (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) (i : Fin S.card) :
    ((clusterInsideIndex S).symm (clusterPermInside S p hp i) : Fin n) =
      p ((clusterInsideIndex S).symm i) := by
  rw [clusterPermInside, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem clusterPermOutside_apply (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) (i : Fin (n - S.card)) :
    ((clusterOutsideIndex S).symm (clusterPermOutside S p hp i) : Fin n) =
      p ((clusterOutsideIndex S).symm i) := by
  rw [clusterPermOutside, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- A permutation that preserves the split has the product of the signs
of its restrictions. -/
theorem clusterPerm_sign (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) :
    p.sign = (clusterPermInside S p hp).sign * (clusterPermOutside S p hp).sign := by
  letI : Fintype {i : Fin n // i ∈ S} := Subtype.fintype (fun i : Fin n => i ∈ S)
  letI : Fintype {i : Fin n // i ∉ S} := Subtype.fintype (fun i : Fin n => i ∉ S)
  let p₁ := p.subtypePerm hp
  let p₂ : Equiv.Perm {i : Fin n // i ∉ S} := p.subtypePerm (fun i => not_congr (hp i))
  have hfac : Equiv.Perm.ofSubtype p₁ * Equiv.Perm.ofSubtype p₂ = p := by
    apply Equiv.ext
    intro i
    rw [Equiv.Perm.mul_apply]
    by_cases hi : i ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem p₂ (fun h => h hi),
        Equiv.Perm.ofSubtype_apply_of_mem p₁ hi]
      rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_mem p₂ hi]
      change Equiv.Perm.ofSubtype p₁ (p i) = p i
      exact Equiv.Perm.ofSubtype_apply_of_not_mem p₁ (fun h => hi ((hp i).mp h))
  calc
    p.sign = (Equiv.Perm.ofSubtype p₁ * Equiv.Perm.ofSubtype p₂).sign :=
      congrArg Equiv.Perm.sign hfac.symm
    _ = p₁.sign * p₂.sign := by rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_ofSubtype,
        Equiv.Perm.sign_ofSubtype]
    _ = _ := by
      change p₁.sign * p₂.sign =
        ((clusterInsideIndex S).permCongr p₁).sign * ((clusterOutsideIndex S).permCongr p₂).sign
      rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]

theorem electronicClusterSpinSplit_comp_perm (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) (s : Spins n) :
    electronicClusterSpinSplit S (s ∘ p) =
      ((electronicClusterSpinSplit S s).1 ∘ clusterPermInside S p hp,
        (electronicClusterSpinSplit S s).2 ∘ clusterPermOutside S p hp) := by
  apply Prod.ext
  · funext i
    change s (p ((clusterInsideIndex S).symm i)) =
      s ((clusterInsideIndex S).symm (clusterPermInside S p hp i))
    rw [clusterPermInside_apply]
  · funext i
    change s (p ((clusterOutsideIndex S).symm i)) =
      s ((clusterOutsideIndex S).symm (clusterPermOutside S p hp i))
    rw [clusterPermOutside_apply]

private theorem electronicClusterFinSplit_left_index (S : Finset (Fin n)) (x : Positions n)
    (i : Fin S.card) : (electronicClusterFinSplit S x).1 i = x ((clusterInsideIndex S).symm i) := by
  simpa only [Equiv.apply_symm_apply] using
    electronicClusterFinSplit_left S x ((clusterInsideIndex S).symm i)

private theorem electronicClusterFinSplit_right_index (S : Finset (Fin n)) (x : Positions n)
    (i : Fin (n - S.card)) : (electronicClusterFinSplit S x).2 i = x ((clusterOutsideIndex S).symm i) := by
  simpa only [Equiv.apply_symm_apply] using
    electronicClusterFinSplit_right S x ((clusterOutsideIndex S).symm i)

theorem electronicClusterFinSplit_comp_perm (S : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) (x : Positions n) :
    electronicClusterFinSplit S (x ∘ p) =
      ((electronicClusterFinSplit S x).1 ∘ clusterPermInside S p hp,
        (electronicClusterFinSplit S x).2 ∘ clusterPermOutside S p hp) := by
  apply Prod.ext
  · funext i
    simp only [Function.comp_apply, electronicClusterFinSplit_left_index, clusterPermInside_apply]
  · funext i
    simp only [Function.comp_apply, electronicClusterFinSplit_right_index, clusterPermOutside_apply]

/-- A product of fermionic fragments has the fermionic sign under
permutations that preserve its two clusters. -/
theorem clusterProduct_perm (S : Finset (Fin n)) {ψ : Spinor S.card} {u : Spinor (n - S.card)}
    (hψ : antisymmetric ψ) (hu : antisymmetric u) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p i ∈ S ↔ i ∈ S) (s : Spins n) (x : Positions n) :
    clusterProduct S ψ u (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) * clusterProduct S ψ u s x := by
  rw [clusterProduct, electronicClusterSpinSplit_comp_perm S p hp s,
    electronicClusterFinSplit_comp_perm S p hp x]
  change ψ ((electronicClusterSpinSplit S s).1 ∘ clusterPermInside S p hp)
      ((electronicClusterFinSplit S x).1 ∘ clusterPermInside S p hp) *
    u ((electronicClusterSpinSplit S s).2 ∘ clusterPermOutside S p hp)
      ((electronicClusterFinSplit S x).2 ∘ clusterPermOutside S p hp) =
    ((p.sign : ℤ) : ℂ) * clusterProduct S ψ u s x
  rw [hψ, hu, clusterPerm_sign S p hp]
  simp only [clusterProduct, Units.val_mul, Int.cast_mul]
  ring

end Isomerization
