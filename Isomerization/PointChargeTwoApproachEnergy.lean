import Isomerization.PointChargeTwoApproaches
import Isomerization.PointChargeSelectedPairBound

open Metric
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The two approaching edges and the possible shared-anchor interaction
are retained exactly. All other repulsion is uniformly bounded. -/
theorem pointChargeEnergy_twoApproaches_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) {i j k l : ι}
    (hki : k ≠ i) (hji : j ≠ i) (hjk : j ≠ k) (hli : l ≠ i) (hlk : l ≠ k)
    {r s h δ : ℝ} (hr : 0 < r) (hs : 0 < s) (hrh : r ≤ h) (hsh : s ≤ h)
    (hδ : 0 < δ - 2 * h) (hx : Pairwise fun a b => δ ≤ dist (x a) (x b)) :
    pointChargeEnergy q (pointChargeTwoApproaches x i j k l r s) ≤
      q i * q j / r + q k * q l / s + (if j = l then q i * q k / (r + s) else 0) +
        (∑ p : ι × ι, |q p.1 * q p.2| / (δ - 2 * h)) / 2 := by
  let y := pointChargeTwoApproaches x i j k l r s
  let E (p : ι × ι) := q p.1 * q p.2 / dist (y p.1) (y p.2)
  let P₀ : Finset (ι × ι) := {(i,j), (j,i), (k,l), (l,k)}
  let P : Finset (ι × ι) := if j = l then insert (i,k) (insert (k,i) P₀) else P₀
  have hP (a b : ι) (hab : a ≠ b)
      (hA : pointChargeApproachAnchor i j k l a = pointChargeApproachAnchor i j k l b) :
      (a,b) ∈ P := by
    have hSub : P₀ ⊆ P := by
      by_cases hjl : j = l
      · simp only [P, if_pos hjl]
        exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · simp [P, hjl]
    rcases pointChargeApproachAnchor_eq_of_ne hki.symm hab hA with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hjl, h⟩
    · exact hSub (by simp [P₀])
    · exact hSub (by simp [P₀])
    · exact hSub (by simp [P₀])
    · exact hSub (by simp [P₀])
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [P, hjl]
      · simp [P, hjl]
  have hBound := pointChargeEnergy_le_selected_add_bound q y P hδ (fun a b hab hN _ =>
    dist_pointChargeTwoApproaches_ge_of_anchor_ne x i j k l hr.le hs.le hrh hsh hx
      (fun h => hN (hP a b hab h)))
  have hLeft : dist (y i) (y j) = r := dist_pointChargeTwoApproaches_left x hji hjk hr.le
  have hRight : dist (y k) (y l) = s := dist_pointChargeTwoApproaches_right x hki hli hlk hs.le
  have hSym (a b : ι) : E (b,a) = E (a,b) := by
    change q b * q a / dist (y b) (y a) = q a * q b / dist (y a) (y b)
    rw [mul_comm, dist_comm]
  have hSum₀ : (∑ p ∈ P₀, E p) = 2 * (q i * q j / r + q k * q l / s) := by
    simp [P₀, Finset.sum_insert, Prod.mk.injEq, hji, hjk, hlk,
      Ne.symm hji, Ne.symm hli, Ne.symm hlk, Ne.symm hki]
    rw [hSym i j, hSym k l]
    change q i * q j / dist (y i) (y j) + _ = _
    simp only [E, hLeft, hRight]
    ring
  have hSum : (∑ p ∈ P, E p) =
      2 * (q i * q j / r + q k * q l / s + if j = l then q i * q k / (r + s) else 0) := by
    by_cases hjl : j = l
    · have hSat : dist (y i) (y k) = r + s := by
        subst l
        exact dist_pointChargeTwoApproaches_satellites_of_same_anchor x hki (add_nonneg hr.le hs.le)
      have hkN : (k,i) ∉ P₀ := by
        simp [P₀, Prod.mk.injEq, hki, hjk.symm, hlk.symm, hli.symm, hji.symm]
      have hiN : (i,k) ∉ insert (k,i) P₀ := by
        simp [P₀, Prod.mk.injEq, hki, Ne.symm hki, Ne.symm hji, Ne.symm hjk, Ne.symm hli, Ne.symm hlk]
      rw [show P = insert (i,k) (insert (k,i) P₀) by simp [P, hjl],
        Finset.sum_insert hiN, Finset.sum_insert hkN, hSym i k, hSum₀, if_pos hjl]
      simp only [E, hSat]
      ring
    · simpa only [P, if_neg hjl, add_zero] using hSum₀
  rw [hSum] at hBound
  linarith only [hBound]

end Isomerization
