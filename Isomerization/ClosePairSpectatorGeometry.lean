import Isomerization.DissociationUpper
import Isomerization.ClusterOccupationGeometry

open Metric Set

noncomputable section
namespace Isomerization

variable {A : Type*}

/-- The `true` side takes the centre of the close pair. The `false` side
keeps the spectator centre. -/
def closePairSpectatorCentres (c : A → Spatial) (i k : A) : Bool → Spatial
  | false => c k
  | true => c i

@[simp] theorem closePairSpectatorCentres_true (c : A → Spatial) (i k : A) :
    closePairSpectatorCentres c i k true = c i := rfl

@[simp] theorem closePairSpectatorCentres_false (c : A → Spatial) (i k : A) :
    closePairSpectatorCentres c i k false = c k := rfl

theorem closePairSpectatorCentres_dist (c : A → Spatial) (i k : A) {D : ℝ}
    (hDist : dist (c i) (c k) = D) (a b : Bool) (hab : a ≠ b) :
    dist (closePairSpectatorCentres c i k a) (closePairSpectatorCentres c i k b) = D := by
  cases a <;> cases b
  · exact (hab rfl).elim
  · simpa only [closePairSpectatorCentres_false, closePairSpectatorCentres_true, dist_comm (c k) (c i)] using hDist
  · exact hDist
  · exact (hab rfl).elim

private theorem closePairSpectator_closedBall_mono_of_extent (c : A → Spatial) (i k : A)
    (coarse : A → Bool) (a : A) {S B : ℝ}
    (hExtent : dist (c a) (closePairSpectatorCentres c i k (coarse a)) + S ≤ B) :
    closedBall (c a) S ⊆ closedBall (closePairSpectatorCentres c i k (coarse a)) B := by
  intro z hz
  apply mem_closedBall.mpr
  exact (dist_triangle z (c a) (closePairSpectatorCentres c i k (coarse a))).trans
    ((add_le_add_right (mem_closedBall.mp hz) _).trans (by linarith only [hExtent]))

/-- For a compact coarse extent at most (D/8), the radius (R=D/4)
meets the separator (4R), contains all fine electronic balls in the
open coarse balls, and bounds all fine nuclear balls by the coarse
nuclear radius (R/2). Each fine label may have its own radii. -/
theorem closePairSpectator_layout_bounds (c : A → Spatial) (i k : A) (coarse : A → Bool)
    (electronic nuclear : A → ℝ) {D : ℝ} (hD : 0 < D) (hDist : dist (c i) (c k) = D)
    (hExtent : ∀ a, dist (c a) (closePairSpectatorCentres c i k (coarse a)) +
      max (electronic a) (nuclear a) ≤ D / 8) :
    let C := closePairSpectatorCentres c i k
    let R := D / 4
    0 < R ∧ (∀ a b, a ≠ b → 4 * R ≤ dist (C a) (C b)) ∧
      (∀ a, closedBall (c a) (electronic a) ⊆ closedBall (C (coarse a)) (R / 2)) ∧
      (∀ a, closedBall (c a) (electronic a) ⊆ ball (C (coarse a)) R) ∧
      (∀ a, closedBall (c a) (nuclear a) ⊆ closedBall (C (coarse a)) (R / 2)) := by
  let C := closePairSpectatorCentres c i k
  let R := D / 4
  have hR : 0 < R := by dsimp only [R]; positivity
  have hB : D / 8 = R / 2 := by dsimp only [R]; ring
  have hElectronic (a : A) : closedBall (c a) (electronic a) ⊆ closedBall (C (coarse a)) (R / 2) := by
    apply closePairSpectator_closedBall_mono_of_extent c i k coarse a
    rw [← hB]
    exact (add_le_add_left (le_max_left _ _) _).trans (hExtent a)
  refine ⟨hR, ?_, hElectronic, ?_, ?_⟩
  · intro a b hab
    rw [closePairSpectatorCentres_dist c i k hDist a b hab]
    linarith
  · intro a z hz
    have hHalf : R / 2 < R := by linarith only [hR]
    exact mem_ball.mpr ((mem_closedBall.mp (hElectronic a hz)).trans_lt hHalf)
  · intro a
    apply closePairSpectator_closedBall_mono_of_extent c i k coarse a
    rw [← hB]
    exact (add_le_add_left (le_max_right _ _) _).trans (hExtent a)

/-- Literal three-label geometry discharges the general extent hypothesis
from the pair distance and any common fine radii. -/
theorem closePairSpectator_extent_of_three (c : A → Spatial) (i j k : A) (coarse : A → Bool)
    (hi : coarse i = true) (hj : coarse j = true) (hk : coarse k = false)
    (hLabels : ∀ a : A, a = i ∨ a = j ∨ a = k) (S B : ℝ) {D : ℝ}
    (hPair : dist (c i) (c j) + max S B ≤ D / 8) :
    ∀ a, dist (c a) (closePairSpectatorCentres c i k (coarse a)) + max S B ≤ D / 8 := by
  have hRadius : max S B ≤ D / 8 := (le_add_of_nonneg_left dist_nonneg).trans hPair
  intro a
  rcases hLabels a with ha | ha | ha
  · rw [ha, hi, closePairSpectatorCentres_true, dist_self, zero_add]
    exact hRadius
  · rw [ha, hj, closePairSpectatorCentres_true, dist_comm (c j) (c i)]
    exact hPair
  · rw [ha, hk, closePairSpectatorCentres_false, dist_self, zero_add]
    exact hRadius

/-- Coarse assignment keeps every electron, including boundary points of
the fine closed cells, inside a coarse open cell. Rigid coarsening of the
occupation numbers only needs the combinatorial map on the assignments. -/
theorem clusterAssignmentClosedCell_subset_closePairSpectator_assignmentCell {n : ℕ}
    (c : A → Spatial) (i k : A) (coarse : A → Bool) (σ : Fin n → A) {S D : ℝ} (hD : 0 < D)
    (hExtent : ∀ a, dist (c a) (closePairSpectatorCentres c i k (coarse a)) + S ≤ D / 8) :
    clusterAssignmentClosedCell S c σ ⊆
      clusterAssignmentCell (D / 4) (closePairSpectatorCentres c i k) (coarse ∘ σ) := by
  intro x hx j
  have h := closePairSpectator_closedBall_mono_of_extent c i k coarse (σ j) (hExtent (σ j))
  exact (mem_closedBall.mp (h (mem_closedBall.mpr (hx j)))).trans_lt (by linarith only [hD])

/-- Grouping the physical nuclei by the coarse label gives actual internal
configurations whose translated centres are the specified pair and
spectator centres. Every coarse internal nucleus has norm at most (R/2). -/
theorem closePairSpectator_nuclear_layout (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → A) (coarse : A → Bool) (c : A → Spatial) (i k : A)
    (B : A → ℝ) (D : ℝ)
    (hCore : ∀ j, dist (Y.val j) (c (ν j)) ≤ B (ν j))
    (hExtent : ∀ a, dist (c a) (closePairSpectatorCentres c i k (coarse a)) + B a ≤ D / 8) :
    let C := closePairSpectatorCentres c i k
    let R := D / 4
    let ν' := coarse ∘ ν
    ∃ Q : ∀ a, Configuration (nuclearFragment m ν' a),
      (∀ a, nuclearFragmentConfiguration m Y ν' a = translate (nuclearFragment m ν' a) (C a) (Q a)) ∧
      ∀ a j, ‖(Q a).val j‖ ≤ R / 2 := by
  let C := closePairSpectatorCentres c i k
  let ν' := coarse ∘ ν
  let Q (a : Bool) := translate (nuclearFragment m ν' a) (-C a) (nuclearFragmentConfiguration m Y ν' a)
  refine ⟨Q, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    funext j
    change (nuclearFragmentConfiguration m Y ν' a).val j =
      (nuclearFragmentConfiguration m Y ν' a).val j + -C a + C a
    abel
  · intro a j
    let l := nuclearFragmentEmbedding m ν' a j
    have hl : coarse (ν l) = a := nuclearFragmentEmbedding_label m ν' a j
    have h := closePairSpectator_closedBall_mono_of_extent c i k coarse (ν l) (hExtent (ν l))
    have hRad := mem_closedBall.mp (h (mem_closedBall.mpr (hCore l)))
    change dist (Y.val l) (C (coarse (ν l))) ≤ D / 8 at hRad
    rw [hl] at hRad
    change ‖Y.val l + - C a‖ ≤ D / 4 / 2
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    linarith only [hRad]

/-- Across the two coarse balls of radius (D/4), particle separation
is at least (D/2). The inverse denominator is at most (2/D), and its
error from the centre denominator is bounded by the sum of the offsets
times (2/D^2). -/
theorem closePairSpectator_invDistance_bounds (c : A → Spatial) (i k : A) {D : ℝ}
    (hD : 0 < D) (hDist : dist (c i) (c k) = D) (a b : Bool) (hab : a ≠ b) {x z : Spatial}
    (hx : x ∈ closedBall (closePairSpectatorCentres c i k a) (D / 4))
    (hz : z ∈ closedBall (closePairSpectatorCentres c i k b) (D / 4)) :
    let C := closePairSpectatorCentres c i k
    D / 2 ≤ dist x z ∧ invDistance x z ≤ 2 / D ∧
      |invDistance x z - D⁻¹| ≤ 2 * (dist x (C a) + dist z (C b)) / D ^ 2 ∧
      |invDistance x z - D⁻¹| ≤ 1 / D := by
  let C := closePairSpectatorCentres c i k
  let d := dist x z
  have hd : D / 2 ≤ d := distance_between_closedBalls (by
    rw [closePairSpectatorCentres_dist c i k hDist a b hab]
    linarith) hx hz
  have hd₀ : 0 < d := (by positivity : 0 < D / 2).trans_le hd
  have hInv : invDistance x z ≤ 2 / D := by
    simpa only [invDistance, d, inv_div] using inv_anti₀ (by positivity : 0 < D / 2) hd
  have hDrift : |d - D| ≤ dist x (C a) + dist z (C b) := by
    simpa only [Real.dist_eq, closePairSpectatorCentres_dist c i k hDist a b hab, d, C] using
      dist_dist_dist_le x z (C a) (C b)
  have hIdentity : d⁻¹ - D⁻¹ = (D - d) / (d * D) := by field_simp [hd₀.ne', hD.ne']
  have hProd : D ^ 2 / 2 ≤ d * D := by
    have h := mul_le_mul_of_nonneg_right hd hD.le
    nlinarith only [h]
  have hErr : |invDistance x z - D⁻¹| ≤ 2 * (dist x (C a) + dist z (C b)) / D ^ 2 := by
    change |d⁻¹ - D⁻¹| ≤ _
    rw [hIdentity, abs_div, abs_of_pos (mul_pos hd₀ hD), abs_sub_comm D d]
    calc
      _ ≤ (dist x (C a) + dist z (C b)) / (d * D) := div_le_div_of_nonneg_right hDrift (by positivity)
      _ ≤ (dist x (C a) + dist z (C b)) / (D ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hProd
      _ = _ := by field_simp [hD.ne']
  refine ⟨hd, hInv, hErr, hErr.trans ?_⟩
  calc
    _ ≤ D / D ^ 2 := div_le_div_of_nonneg_right (by linarith only [mem_closedBall.mp hx, mem_closedBall.mp hz])
      (by positivity)
    _ = _ := by field_simp [hD.ne']

end Isomerization
