import Isomerization.ScaledProductBallCutoff
import Isomerization.ClusterSlicing

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The cutoff used on a two-fragment assignment is the product of the
same single-fragment cutoffs in split coordinates. -/
theorem scaledProductBallCutoff_split (S : Finset (Fin n)) (a b : Spatial) (R : ℝ)
    (x : Positions n) :
    scaledProductBallCutoff (fun i => if i ∈ S then a else b) R x =
      scaledProductBallCutoff (fun _ : Fin S.card => a) R (electronicClusterFinSplit S x).1 *
        scaledProductBallCutoff (fun _ : Fin (n - S.card) => b) R (electronicClusterFinSplit S x).2 := by
  let e : (Fin S.card ⊕ Fin (n - S.card)) ≃ Fin n :=
    ((clusterInsideIndex S).symm.sumCongr (clusterOutsideIndex S).symm).trans
      (Equiv.sumCompl (fun i : Fin n => i ∈ S))
  let f (i : Fin n) := ballPartition 1 0 false ((R / 16)⁻¹ • (x i - if i ∈ S then a else b))
  let g (i : Fin S.card) :=
    ballPartition 1 0 false ((R / 16)⁻¹ • ((electronicClusterFinSplit S x).1 i - a))
  let h (i : Fin (n - S.card)) :=
    ballPartition 1 0 false ((R / 16)⁻¹ • ((electronicClusterFinSplit S x).2 i - b))
  have hf₁ (i : Fin S.card) : f (e (Sum.inl i)) = g i := by
    let j := (clusterInsideIndex S).symm i
    have hLeft : (electronicClusterFinSplit S x).1 i = x j := by
      simpa only [j, Equiv.apply_symm_apply] using electronicClusterFinSplit_left S x j
    change f j = g i
    simp only [f, g, if_pos j.property, hLeft]
  have hf₂ (i : Fin (n - S.card)) : f (e (Sum.inr i)) = h i := by
    let j := (clusterOutsideIndex S).symm i
    have hRight : (electronicClusterFinSplit S x).2 i = x j := by
      simpa only [j, Equiv.apply_symm_apply] using electronicClusterFinSplit_right S x j
    change f j = h i
    simp only [f, h, if_neg j.property, hRight]
  change (∏ i, f i) = (∏ i, g i) * ∏ j, h j
  calc
    _ = ∏ i : Fin S.card ⊕ Fin (n - S.card), f (e i) := (Equiv.prod_comp e f).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      simp only [hf₁, hf₂]

end Isomerization
