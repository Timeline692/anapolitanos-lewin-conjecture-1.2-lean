import Isomerization.ClusterSpinSlice

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem clusterComplementCard (S : Finset (Fin n)) : (Sᶜ : Finset (Fin n)).card = n - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

theorem clusterComplementRemainder (S : Finset (Fin n)) : n - (Sᶜ : Finset (Fin n)).card = S.card := by
  rw [clusterComplementCard, Nat.sub_sub_self]
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S

private theorem orderEmbOfFin_eq_of_eq (S T : Finset (Fin n)) (h : S = T)
    {a b : ℕ} (ha : S.card = a) (hb : T.card = b) (i : Fin a) (hab : a = b) :
    S.orderEmbOfFin ha i = T.orderEmbOfFin hb (Fin.cast hab i) := by
  subst T
  subst a
  subst b
  rfl

/-- The chosen enumeration of the complement as an inside set is the same
enumeration used for the outside coordinates of the original split. -/
theorem clusterInsideIndex_compl_symm_eq (S : Finset (Fin n)) (i : Fin (Sᶜ : Finset (Fin n)).card) :
    ((clusterInsideIndex Sᶜ).symm i : Fin n) =
      ((clusterOutsideIndex S).symm (Fin.cast (clusterComplementCard S) i) : Fin n) := by
  rw [clusterInsideIndex_symm_coe, clusterOutsideIndex_symm_coe]
  exact orderEmbOfFin_eq_of_eq Sᶜ Sᶜ rfl rfl _ i _

theorem clusterOutsideIndex_compl_symm_eq (S : Finset (Fin n)) (i : Fin (n - (Sᶜ : Finset (Fin n)).card)) :
    ((clusterOutsideIndex Sᶜ).symm i : Fin n) =
      ((clusterInsideIndex S).symm (Fin.cast (clusterComplementRemainder S) i) : Fin n) := by
  rw [clusterOutsideIndex_symm_coe, clusterInsideIndex_symm_coe]
  exact orderEmbOfFin_eq_of_eq (Sᶜ)ᶜ S (compl_compl S) _ rfl i _

theorem electronicClusterSpinSplit_compl_fst (S : Finset (Fin n)) (s : Spins n) :
    (electronicClusterSpinSplit Sᶜ s).1 =
      (electronicClusterSpinSplit S s).2 ∘ Fin.cast (clusterComplementCard S) := by
  funext i
  exact congrArg s (clusterInsideIndex_compl_symm_eq S i)

theorem electronicClusterSpinSplit_compl_snd (S : Finset (Fin n)) (s : Spins n) :
    (electronicClusterSpinSplit Sᶜ s).2 =
      (electronicClusterSpinSplit S s).1 ∘ Fin.cast (clusterComplementRemainder S) := by
  funext i
  exact congrArg s (clusterOutsideIndex_compl_symm_eq S i)

theorem electronicClusterFinSplit_compl_fst (S : Finset (Fin n)) (x : Positions n) :
    (electronicClusterFinSplit Sᶜ x).1 =
      (electronicClusterFinSplit S x).2 ∘ Fin.cast (clusterComplementCard S) := by
  funext i
  have h₁ := electronicClusterFinSplit_left Sᶜ x ((clusterInsideIndex Sᶜ).symm i)
  have h₂ := electronicClusterFinSplit_right S x ((clusterOutsideIndex S).symm (Fin.cast (clusterComplementCard S) i))
  simp only [Equiv.apply_symm_apply] at h₁ h₂
  exact h₁.trans ((congrArg x (clusterInsideIndex_compl_symm_eq S i)).trans h₂.symm)

theorem electronicClusterFinSplit_compl_snd (S : Finset (Fin n)) (x : Positions n) :
    (electronicClusterFinSplit Sᶜ x).2 =
      (electronicClusterFinSplit S x).1 ∘ Fin.cast (clusterComplementRemainder S) := by
  funext i
  have h₁ := electronicClusterFinSplit_right Sᶜ x ((clusterOutsideIndex Sᶜ).symm i)
  have h₂ := electronicClusterFinSplit_left S x ((clusterInsideIndex S).symm (Fin.cast (clusterComplementRemainder S) i))
  simp only [Equiv.apply_symm_apply] at h₁ h₂
  exact h₁.trans ((congrArg x (clusterOutsideIndex_compl_symm_eq S i)).trans h₂.symm)

end Isomerization
