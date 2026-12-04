import Isomerization.ClosePairSpectatorEnergy
import Isomerization.GroundFragmentTranslationExitGeometry
import Isomerization.Scales

open Function Set

noncomputable section
namespace Isomerization

private theorem spectator_error_le_inverseSixth
    {B η α d D : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hα : 0 < α) (hd : 1 ≤ d)
    (hscale : η * d ^ 24 ≤ D) (hlarge : (B / η) / α < d) :
    B / D ≤ α / d ^ 6 := by
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  calc
    B / D ≤ B / (η * d ^ 24) := div_le_div_of_nonneg_left hB (by positivity) hscale
    _ = (B / η) / d ^ 24 := by rw [div_div]
    _ ≤ α / d ^ 6 := (spectator_error_lt_margin hα hd hlarge).le

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- At a distant spectator scale the error of removing the spectator
uses at most half of the sixth-order decrease of the fine sector. -/
theorem fragmentGroundEnergy_closePair_lt_of_powerSeparated_dirichlet_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (c : ι → Spatial) (C : Bool → Spatial) {s B η α d D : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hd : 1 ≤ d) (hscale : η * d ^ 24 ≤ D)
    (hlarge : (8 * (n : ℝ) * (m.electrons : ℝ) / η) / (α / 2) < d)
    (hSep : Pairwise fun a b => D ≤ dist (C a) (C b))
    (hCore : ∀ a, dist (Y.val a) (c (ν a)) ≤ B)
    (hExtent : ∀ a, dist (c a) (C (closePairGroup i j a)) + max s B ≤ D / 8)
    (q : ElectronAllocation ι n)
    (hActive : (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty)
    (hEnergy : closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) <
      clusterOccupationThreshold m Y ν q - α / d ^ 6) :
    fragmentGroundEnergy (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j})
        (q.val i + q.val j) <
      fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y ν i) (q.val i) +
        fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (q.val j) -
        (α / 2) / d ^ 6 := by
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  have hD : 0 < D := (show 0 < η * d ^ 24 by positivity).trans_le hscale
  have hNuc (a : Fin m.nuclei) : dist (Y.val a) (C (closePairGroup i j (ν a))) ≤ D / 8 := by
    have hB := (add_le_add_left (le_max_right s B) _).trans (hExtent (ν a))
    exact (dist_triangle _ (c (ν a)) _).trans (by linarith only [hB, hCore a])
  have hContain (a : ι) : s + dist (c a) (C (closePairGroup i j a)) ≤ D / 4 := by
    have hS := (add_le_add_left (le_max_left s B) _).trans (hExtent a)
    linarith only [hS, hD]
  have hError :
      (n : ℝ) * ((m.electrons : ℝ) * (D / 4 - D / 8)⁻¹) ≤ (α / 2) / d ^ 6 := by
    calc
      _ = 8 * (n : ℝ) * (m.electrons : ℝ) / D := by field_simp [hD.ne']; ring
      _ ≤ _ := spectator_error_le_inverseSixth (by positivity) hη (by positivity) hd hscale hlarge
  apply fragmentGroundEnergy_closePair_lt_of_dirichlet_margin m Y ν hij hik hjk hCover c C
    (by positivity : 0 < D / 4) (by linarith only [hD] : D / 8 < D / 4)
    (fun a b hab => by linarith only [hSep hab]) hNuc hContain q hActive hError
  convert hEnergy using 1; ring

omit [DecidableEq ι] in
/-- A small rigid exit preserves the near-pair scale and a fixed
fraction of the power-separated spectator scale. -/
theorem closePairSpectator_scales_of_small_shift
    (c : ι → Spatial) (i j k : ι) (y : FragmentDisplacements ι) {r : ℝ}
    (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) (hrLarge : 1 / η ≤ r)
    (hnear : dist (c i) (c j) = r) (hfar : η * r ^ 24 ≤ dist (c i) (c k))
    (hy : ‖y‖ ≤ r / 4) :
    let c' := c + fragmentBlockDisplacement y
    let d := dist (c' i) (c' j)
    let D := dist (c' i) (c' k)
    r / 2 ≤ d ∧ d ≤ 2 * r ∧ (η / (2 ^ 25 : ℝ)) * d ^ 24 ≤ D := by
  dsimp only [Pi.add_apply]
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hpower : r ≤ η * r ^ 24 := calc
    _ = r * 1 := (mul_one _).symm
    _ ≤ r * (r * η) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp hrLarge) hr₀
    _ = η * r ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hη.le
  have hNear := dist_dist_shiftedFragmentCentres_le c y i j
  have hFar := dist_dist_shiftedFragmentCentres_le c y i k
  rw [Real.dist_eq, hnear] at hNear
  rw [Real.dist_eq] at hFar
  refine ⟨by linarith only [(abs_le.mp hNear).1, hy],
    by linarith only [(abs_le.mp hNear).2, hy, hr₀], ?_⟩
  have hd := pow_le_pow_left₀ dist_nonneg
    (show dist (c i + fragmentBlockDisplacement y i) (c j + fragmentBlockDisplacement y j) ≤
      2 * r by linarith only [(abs_le.mp hNear).2, hy, hr₀]) 24
  calc
    _ ≤ (η / (2 ^ 25 : ℝ)) * (2 * r) ^ 24 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = η * r ^ 24 / 2 := by rw [mul_pow]; ring
    _ ≤ _ := by linarith only [(abs_le.mp hFar).1, hfar, hpower, hy]

/-- The exit's sixth-order gain in terms of the starting near-pair
distance is still a sixth-order gain in terms of the final distance. -/
theorem energy_lt_threshold_sub_inverseSixth_of_exit
    {Eout Ein T β r d : ℝ} (hr : 0 < r) (hβ : 0 < β) (hd : r / 2 ≤ d)
    (hIn : Ein ≤ T) (hOut : Eout < Ein - β / r ^ 6) :
    Eout < T - (β / 64) / d ^ 6 := by
  have hd₀ : 0 < d := (by positivity : 0 < r / 2).trans_le hd
  have hMargin : (β / 64) / d ^ 6 ≤ β / r ^ 6 := by
    calc
      _ ≤ (β / 64) / (r / 2) ^ 6 := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hd _)
      _ = _ := by field_simp [hr.ne']; ring
  linarith only [hIn, hOut, hMargin]

end Isomerization
