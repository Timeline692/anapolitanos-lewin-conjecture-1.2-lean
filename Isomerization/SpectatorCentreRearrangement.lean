import Isomerization.SpatialFiniteBallExterior

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- One spectator changes position while the path stays outside the
fixed core ball of radius `2 * H` and each stationary spectator ball of radius `H`. -/
def SpectatorCentreMove (a : Spatial) (H : ℝ) (c d : ι → Spatial) : Prop :=
  ∃ k, (∀ j ≠ k, d j = c j) ∧
    JoinedIn {z : Spatial | 2 * H ≤ dist z a ∧ ∀ j ≠ k, H ≤ dist z (c j)} (c k) (d k)

def CountedSpectatorCentreMove (a : Spatial) (H : ℝ)
    (c d : ℕ × (ι → Spatial)) : Prop :=
  d.1 = c.1 + 1 ∧ SpectatorCentreMove a H c.2 d.2

omit [Fintype ι] in
theorem spectatorCentreMove_path_avoids_close_companion
    {a b z : Spatial} {H : ℝ} (hab : dist a b ≤ H) (hz : 2 * H ≤ dist z a) :
    H ≤ dist z b := by
  have hTri := dist_triangle z b a
  rw [dist_comm b a] at hTri
  linarith only [hab, hz, hTri]

private theorem joinedIn_spectator_centre_exterior (a : Spatial) {H : ℝ} (hH : 0 < H)
    (c : ι → Spatial) (k : ι) (hcore : ∀ j ≠ k, 3 * H ≤ dist (c j) a)
    (hsep : Pairwise fun i j => 2 * H ≤ dist (c i) (c j))
    {x y : Spatial} (hx : 2 * H ≤ dist x a ∧ ∀ j ≠ k, H ≤ dist x (c j))
    (hy : 2 * H ≤ dist y a ∧ ∀ j ≠ k, H ≤ dist y (c j)) :
    JoinedIn {z : Spatial | 2 * H ≤ dist z a ∧ ∀ j ≠ k, H ≤ dist z (c j)} x y := by
  classical
  let p : Option {j : ι // j ≠ k} → Spatial := fun j => j.elim a (fun j => c j.val)
  let r : Option {j : ι // j ≠ k} → ℝ := fun j => j.elim (2 * H) (fun _ => H)
  have hp : ∀ j, 0 < r j := by
    rintro (_ | _)
    · exact mul_pos (by norm_num) hH
    · exact hH
  have hPair : Pairwise fun i j => r i + r j ≤ dist (p i) (p j) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · change 2 * H + H ≤ dist a (c j.val)
      rw [dist_comm a]
      linarith only [hcore j.val j.property]
    · change H + 2 * H ≤ dist (c i.val) a
      linarith only [hcore i.val i.property]
    · change H + H ≤ dist (c i.val) (c j.val)
      have hne : i.val ≠ j.val := fun h => hij (congrArg some (Subtype.ext h))
      linarith only [hsep hne]
  have hEnds {z : Spatial} (hz : 2 * H ≤ dist z a ∧ ∀ j ≠ k, H ≤ dist z (c j)) :
      ∀ j, r j ≤ dist z (p j) := by
    rintro (_ | j)
    · exact hz.1
    · exact hz.2 j.val j.property
  exact (joinedIn_spatial_exterior_of_pairwise_separated_balls p r hp hPair (hEnds hx) (hEnds hy)).mono
    (fun _ hz => ⟨hz none, fun j hj => hz (some ⟨j, hj⟩)⟩)

private theorem spectatorCentreMoves_of_mixed_separation (a : Spatial) {H : ℝ} (hH : 0 < H)
    (c d : ι → Spatial) (hc : ∀ i, 3 * H ≤ dist (c i) a) (hd : ∀ i, 3 * H ≤ dist (d i) a)
    (hMixed : ∀ i j, i ≠ j → ∀ x ∈ ({c i, d i} : Set Spatial),
      ∀ y ∈ ({c j, d j} : Set Spatial), 2 * H ≤ dist x y) (n : ℕ) :
    Relation.ReflTransGen (CountedSpectatorCentreMove a H) (n, c) (n + Fintype.card ι, d) := by
  classical
  let layout (s : Finset ι) (i : ι) := if i ∈ s then d i else c i
  have hmem (s : Finset ι) (i : ι) : layout s i ∈ ({c i, d i} : Set Spatial) := by
    by_cases hi : i ∈ s <;> simp [layout, hi]
  have hFar (s : Finset ι) (i : ι) : 3 * H ≤ dist (layout s i) a := by
    by_cases hi : i ∈ s
    · simpa only [layout, if_pos hi] using hd i
    · simpa only [layout, if_neg hi] using hc i
  have hPair (s : Finset ι) : Pairwise fun i j => 2 * H ≤ dist (layout s i) (layout s j) :=
    fun i j hij => hMixed i j hij _ (hmem s i) _ (hmem s j)
  have hReach (s : Finset ι) :
      Relation.ReflTransGen (CountedSpectatorCentreMove a H) (n, c) (n + s.card, layout s) := by
    induction s using Finset.induction_on with
    | empty =>
      have hEq : layout ∅ = c := by funext i; simp [layout]
      simpa only [hEq, Finset.card_empty, Nat.add_zero] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen (CountedSpectatorCentreMove a H) (n, c) (n, c))
    | @insert k s hks ih =>
      refine .tail ih ⟨?_, k, ?_, ?_⟩
      · simp only [Finset.card_insert_of_notMem hks, Nat.add_assoc]
      · intro j hj
        simp only [layout, Finset.mem_insert, hj, false_or]
      apply joinedIn_spectator_centre_exterior a hH (layout s) k (fun j _ => hFar s j) (hPair s)
      · exact ⟨by linarith only [hH, hFar s k], fun j hj => by
          linarith only [hH, hPair s hj.symm]⟩
      refine ⟨by linarith only [hH, hFar (insert k s) k], fun j hj => ?_⟩
      have h := hMixed k j hj.symm _ (hmem (insert k s) k) _ (hmem s j)
      linarith only [hH, h]
  have hEq : layout Finset.univ = d := by funext i; simp [layout]
  simpa only [hEq, Finset.card_univ] using hReach Finset.univ

/-- Two individually separated spectator layouts can be joined by finitely
many one-at-a-time moves. Intermediate parking sites avoid both layouts,
so no separation between a source site and a target site is required. -/
theorem spectatorCentreMoves_of_separated_layouts (a : Spatial) {H : ℝ} (hH : 0 < H)
    (c d : ι → Spatial) (hc : ∀ i, 3 * H ≤ dist (c i) a) (hd : ∀ i, 3 * H ≤ dist (d i) a)
    (hcc : Pairwise fun i j => 2 * H ≤ dist (c i) (c j))
    (hdd : Pairwise fun i j => 2 * H ≤ dist (d i) (d j)) :
    Relation.ReflTransGen (CountedSpectatorCentreMove a H) (0, c) (2 * Fintype.card ι, d) := by
  classical
  obtain ⟨e, he⟩ := exists_norm_eq Spatial zero_le_one
  let B := ‖a‖ + (∑ i, (‖c i‖ + ‖d i‖)) + 3 * H
  let f := Fintype.equivFin ι
  let p (i : ι) := (B + (2 * H) * (f i).val) • e
  have hSum : 0 ≤ ∑ i, (‖c i‖ + ‖d i‖) :=
    Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hB (z : Spatial) (hz : ‖z‖ ≤ B - 3 * H) (i : ι) : 3 * H ≤ dist (p i) z := by
    have hShift : 0 ≤ (2 * H) * ((f i).val : ℝ) := by positivity
    have hScalar : 0 ≤ B + (2 * H) * ((f i).val : ℝ) := by
      dsimp only [B]
      linarith only [norm_nonneg a, hSum, hH, hShift]
    have hp : ‖p i‖ = B + (2 * H) * ((f i).val : ℝ) := by
      simp only [p, norm_smul, Real.norm_of_nonneg hScalar, he, mul_one]
    have hTri := norm_sub_norm_le (p i) z
    rw [hp, ← dist_eq_norm] at hTri
    linarith only [hz, hTri, hShift]
  have hpCore (i : ι) : 3 * H ≤ dist (p i) a :=
    hB a (by dsimp only [B]; linarith only [hSum]) i
  have hOldNew (i : ι) : ‖c i‖ ≤ B - 3 * H ∧ ‖d i‖ ≤ B - 3 * H := by
    have hs : ‖c i‖ + ‖d i‖ ≤ ∑ j, (‖c j‖ + ‖d j‖) :=
      Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
    dsimp only [B]
    exact ⟨by linarith only [hs, norm_nonneg a, norm_nonneg (d i)],
      by linarith only [hs, norm_nonneg a, norm_nonneg (c i)]⟩
  have hpp : Pairwise fun i j => 2 * H ≤ dist (p i) (p j) := by
    intro i j hij
    have hf : (f i).val ≠ (f j).val := fun h => hij (f.injective (Fin.ext h))
    have hIndex : 1 ≤ |((f i).val : ℝ) - (f j).val| := by
      rcases lt_or_gt_of_ne hf with hlt | hgt
      · have hCast : ((f i).val : ℝ) + 1 ≤ (f j).val := by exact_mod_cast (show (f i).val + 1 ≤ (f j).val by omega)
        rw [abs_of_nonpos (by linarith only [hCast])]
        linarith only [hCast]
      · have hCast : ((f j).val : ℝ) + 1 ≤ (f i).val := by exact_mod_cast (show (f j).val + 1 ≤ (f i).val by omega)
        rw [abs_of_nonneg (by linarith only [hCast])]
        linarith only [hCast]
    rw [dist_eq_norm]
    change 2 * H ≤ ‖(B + (2 * H) * ((f i).val : ℝ)) • e -
      (B + (2 * H) * ((f j).val : ℝ)) • e‖
    rw [← sub_smul, show (B + (2 * H) * ((f i).val : ℝ)) - (B + (2 * H) * ((f j).val : ℝ)) =
      (2 * H) * (((f i).val : ℝ) - (f j).val) by ring, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * H)]
    exact le_mul_of_one_le_right (by positivity) hIndex
  have hMixed₁ : ∀ i j, i ≠ j → ∀ x ∈ ({c i, p i} : Set Spatial),
      ∀ y ∈ ({c j, p j} : Set Spatial), 2 * H ≤ dist x y := by
    intro i j hij x hx y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hcc hij
    · rw [dist_comm]
      exact (by linarith only [hH] : 2 * H ≤ 3 * H).trans (hB _ (hOldNew i).1 j)
    · exact (by linarith only [hH] : 2 * H ≤ 3 * H).trans (hB _ (hOldNew j).1 i)
    · exact hpp hij
  have hMixed₂ : ∀ i j, i ≠ j → ∀ x ∈ ({p i, d i} : Set Spatial),
      ∀ y ∈ ({p j, d j} : Set Spatial), 2 * H ≤ dist x y := by
    intro i j hij x hx y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hpp hij
    · exact (by linarith only [hH] : 2 * H ≤ 3 * H).trans (hB _ (hOldNew j).2 i)
    · rw [dist_comm]
      exact (by linarith only [hH] : 2 * H ≤ 3 * H).trans (hB _ (hOldNew i).2 j)
    · exact hdd hij
  have hStep₁ := spectatorCentreMoves_of_mixed_separation a hH c p hc hpCore hMixed₁ 0
  have hStep₂ := spectatorCentreMoves_of_mixed_separation a hH p d hpCore hd hMixed₂ (Fintype.card ι)
  simp only [zero_add] at hStep₁
  simpa only [two_mul] using hStep₁.trans hStep₂

end Isomerization
