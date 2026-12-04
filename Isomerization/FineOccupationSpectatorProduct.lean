import Isomerization.FineOccupationRawContact
import Isomerization.ClusterProductPermutation

open scoped ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} {n : ℕ}

open private electronicClusterFinSplit_left_index electronicClusterFinSplit_right_index
  from Isomerization.ClusterProductPermutation in
set_option maxHeartbeats 5500000 in
/-- Joining a supported correlated fine-cell state and an independent
antisymmetric spectator retains the exact fine-cell support and sign. -/
theorem clusterProduct_fineOccupation_support_and_sign
    (σ : Fin n → ι) (a : ι) (S : Finset (Fin n))
    (hInside : ∀ i ∈ S, σ i ≠ a) (hOutside : ∀ i ∉ S, σ i = a)
    (c : ι → Spatial) (r : ℝ) (u : Spinor S.card) (v : Spinor (n - S.card))
    (hL : ∀ s x, u s x ≠ 0 → ∀ i, dist (x i) (c (σ ((clusterInsideIndex S).symm i).val)) < r)
    (hR : ∀ s x, v s x ≠ 0 → ∀ i, dist (x i) (c a) < r)
    (hAntiU : ∀ p : Equiv.Perm (Fin S.card),
      (∀ i, σ ((clusterInsideIndex S).symm (p i)).val = σ ((clusterInsideIndex S).symm i).val) → ∀ s x,
      u (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * u s x)
    (hAntiV : antisymmetric v) :
    (∀ s x, clusterProduct S u v s x ≠ 0 → x ∈ clusterAssignmentCell r c σ) ∧
    ∀ p : Equiv.Perm (Fin n), σ ∘ p = σ → ∀ s x,
      clusterProduct S u v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * clusterProduct S u v s x := by
  constructor
  · intro s x hx i
    have h := mul_ne_zero_iff.mp hx
    by_cases hi : i ∈ S
    · let j := clusterInsideIndex S ⟨i, hi⟩
      have hj : (clusterInsideIndex S).symm j = ⟨i, hi⟩ := (clusterInsideIndex S).symm_apply_apply _
      have hPos := hL _ _ h.1 j
      rwa [electronicClusterFinSplit_left_index, hj] at hPos
    · let j := clusterOutsideIndex S ⟨i, hi⟩
      have hj : (clusterOutsideIndex S).symm j = ⟨i, hi⟩ := (clusterOutsideIndex S).symm_apply_apply _
      have hPos := hR _ _ h.2 j
      rw [electronicClusterFinSplit_right_index, hj] at hPos
      rwa [hOutside i hi]
  · intro p hp s x
    have hS (i : Fin n) : i ∈ S ↔ σ i ≠ a := ⟨hInside i, fun h => by
      classical
      by_contra! hi
      exact h (hOutside i hi)⟩
    have hPerm (i : Fin n) : σ (p i) = σ i := congrFun hp i
    have hP (i : Fin n) : p i ∈ S ↔ i ∈ S := by rw [hS, hS, hPerm]
    have hLperm (i : Fin S.card) : σ ((clusterInsideIndex S).symm (clusterPermInside S p hP i)).val =
        σ ((clusterInsideIndex S).symm i).val := by
      rw [clusterPermInside_apply, hPerm]
    rw [clusterProduct, electronicClusterSpinSplit_comp_perm S p hP s,
      electronicClusterFinSplit_comp_perm S p hP x]
    dsimp only
    rw [hAntiU _ hLperm, hAntiV, clusterPerm_sign S p hP]
    simp only [clusterProduct, Units.val_mul, Int.cast_mul]
    ring

open private electronicClusterFinSplit_left_index electronicClusterFinSplit_right_index
  from Isomerization.ClusterProductPermutation in
/-- At the exact first contact of the independent spectator, rigid fine
transport leaves the correlated old representative intact and translates
only the spectator factor in the raw product. -/
theorem clusterProduct_ionicMovedCentres_displacement [DecidableEq ι]
    (σ : Fin n → ι) (a : ι) (S : Finset (Fin n))
    (hInside : ∀ i ∈ S, σ i ≠ a) (hOutside : ∀ i ∉ S, σ i = a)
    (c : ι → Spatial) (z : Spatial) (u : Spinor S.card) (v : Spinor (n - S.card)) :
    (fun s x => clusterProduct S u v s (x - assignmentCentreDisplacement σ c (ionicMovedCentres c a z))) =
      clusterProduct S u (translateSpinor z v) := by
  let d := assignmentCentreDisplacement σ c (ionicMovedCentres c a z)
  have hIn (i : Fin S.card) : d ((clusterInsideIndex S).symm i).val = 0 := by
    simp only [d, assignmentCentreDisplacement, ionicMovedCentres,
      if_neg (hInside _ ((clusterInsideIndex S).symm i).property), add_zero, sub_self]
  have hOut (i : Fin (n - S.card)) : d ((clusterOutsideIndex S).symm i).val = z := by
    simp only [d, assignmentCentreDisplacement, ionicMovedCentres,
      if_pos (hOutside _ ((clusterOutsideIndex S).symm i).property), add_sub_cancel_left]
  funext s x
  have hL : (electronicClusterFinSplit S (x - d)).1 = (electronicClusterFinSplit S x).1 := by
    funext i
    simp only [electronicClusterFinSplit_left_index, Pi.sub_apply, hIn, sub_zero]
  have hR : (electronicClusterFinSplit S (x - d)).2 = (electronicClusterFinSplit S x).2 + fun _ => -z := by
    funext i
    simp only [electronicClusterFinSplit_right_index, sub_eq_add_neg, Pi.add_apply, Pi.neg_apply, hOut]
  change u _ (electronicClusterFinSplit S (x - d)).1 * v _ (electronicClusterFinSplit S (x - d)).2 = _
  rw [hL, hR]
  rfl

end Isomerization
