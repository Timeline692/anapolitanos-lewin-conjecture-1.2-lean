import Isomerization.MultiClusterSelectedFieldBudget
import Isomerization.MultiClusterDecoupledTrialUpper

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]

/-- A fixed fraction of the contact radius satisfies the charge budget
for all allocations of the molecule. -/
theorem exists_power_contact_radius_factor (m : Molecule) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 16 ∧ 4 * η * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ 1 / 8 := by
  let A := (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
  have hA : 0 ≤ A := sq_nonneg _
  have hD : 0 < 32 * (A + 1) := by linarith only [hA]
  let η := 1 / (32 * (A + 1))
  refine ⟨η, one_div_pos.mpr hD, ?_, ?_⟩
  · change 1 / (32 * (A + 1)) ≤ 1 / 16
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hA])
  change 4 * η * A ≤ 1 / 8
  have hEq : 4 * η * A = (4 * A) / (32 * (A + 1)) := by dsimp only [η]; ring
  rw [hEq]
  exact (div_le_iff₀ hD).mpr (by linarith only [hA])

set_option maxHeartbeats 6000000 in
/-- At a buffered charged entrance, the power-separated scales make the
field cutoff small enough to exclude a like-charged first contact.
The transported normalized trial and spectator gaps are retained. -/
theorem chargedIonicPhysical_reaches_nonrepulsive_power_contact_of_buffer
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (a : ι) (q : ElectronAllocation ι m.electrons)
    (hCharge : ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0)
    {η γ r s : ℝ} (hη : 0 < η) (hηSmall : η ≤ 1 / 16) (hγ : 0 < γ)
    (hηCharge : 4 * η * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ 1 / 8)
    (hsLarge : max 4 (2 * (12 * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) + γ)) ≤ s)
    (hPower : s ^ (24 : ℕ) = r) (c : ι → Spatial)
    (hc : Pairwise fun i j => r / 2 ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ η * s)
    (u : closedDirichletFormDomain (clusterOccupationSector (η * s) c q)) (hu : closedMass u.val = 1)
    {h : ℝ} (hEntry : closedFragmentEnergyForm m Y m.electrons u.val < h - γ / r ^ (6 : ℕ)) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
    ∃ (b : ι) (z : Spatial) (W : Configuration m), b ≠ a ∧
      dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s ∧
      (∀ k, k ≠ a → k ≠ b →
        r / 2 - s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z k) ∧
        r / 2 ≤ dist (ionicMovedCentres c a z b) (ionicMovedCentres c a z k)) ∧
      (Q a * Q b < 0 ∨ Q b = 0) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (η * s) (ionicMovedCentres c a z) q),
        closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h := by
  intro Q
  obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
  let M := 2 * (m.electrons : ℝ)
  let t := η * s
  let L := r / 2
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent t c σ (formEmbedding m.electrons u.val))
  let θ := F 0 + γ / r ^ (6 : ℕ)
  have hs₄ : 4 ≤ s := (le_max_left _ _).trans hsLarge
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 4).trans hs₄
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hr₁ : 1 ≤ r := by rw [← hPower]; exact one_le_pow₀ hs₁
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have ht : 0 < t := mul_pos hη hs
  have hSq : s ^ (2 : ℕ) ≤ r := by
    rw [← hPower]
    exact pow_le_pow_right₀ hs₁ (by decide : (2 : ℕ) ≤ 24)
  have h4s : 4 * s ≤ r := by
    rw [pow_two] at hSq
    exact (mul_le_mul_of_nonneg_right hs₄ hs.le).trans hSq
  have htSmall : 4 * t < s := by
    have h := mul_le_mul_of_nonneg_right hηSmall hs.le
    dsimp only [t]
    linarith only [h, hs]
  have hL : s + 4 * t ≤ L := by dsimp only [L]; linarith only [h4s, htSmall]
  have htL : 4 * t ≤ L := by linarith only [hL, hs]
  have hc₀ (j : ι) (hj : j ≠ a) : L ≤ dist (0 : Spatial) (c j - c a) := by
    rw [dist_comm, dist_zero_right, ← dist_eq_norm]
    exact hc hj
  have hF₀ : F 0 ≤ (4 / r) * M ^ (2 : ℕ) := by
    have hAbs := abs_representativeIonicShiftField_le_of_stationaryCentre_separation
      m Y ν σ a q hσ ht c (fun i j hij => htL.trans (hc hij)) hY u htL hc₀
    change |F 0| ≤ ((2 / L) * M ^ (2 : ℕ)) * closedMass u.val at hAbs
    rw [hu, mul_one, show 2 / L = 4 / r by dsimp only [L]; ring] at hAbs
    exact (le_abs_self _).trans hAbs
  have hThreshold : θ ≤ (4 / r) * M ^ (2 : ℕ) + γ / r := by
    have hrPow : r ≤ r ^ (6 : ℕ) := by simpa only [pow_one] using
      (pow_le_pow_right₀ hr₁ (by norm_num : (1 : ℕ) ≤ 6))
    exact add_le_add hF₀ (div_le_div_of_nonneg_left hγ.le hr hrPow)
  have hNear : (4 * t / s ^ (2 : ℕ)) * M ^ (2 : ℕ) ≤ (1 / 8) / s := by
    have hRewrite : (4 * t / s ^ (2 : ℕ)) * M ^ (2 : ℕ) = (4 * η * M ^ (2 : ℕ)) / s := by
      dsimp only [t]
      field_simp
    rw [hRewrite]
    exact div_le_div_of_nonneg_right hηCharge hs.le
  have hFar : (2 / (L - s)) * M ^ (2 : ℕ) ≤ (8 / r) * M ^ (2 : ℕ) := by
    have hR : r / 4 ≤ L - s := by dsimp only [L]; linarith only [h4s]
    have hRate : 2 / (L - s) ≤ 2 / (r / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hR
    rw [show 2 / (r / 4) = 8 / r by ring] at hRate
    exact mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
  have hRlarge : (12 * M ^ (2 : ℕ) + γ) / r ≤ (1 / 2) / s := by
    have hsmall : 2 * (12 * M ^ (2 : ℕ) + γ) ≤ s := (le_max_right _ _).trans hsLarge
    have hprod := (mul_le_mul_of_nonneg_right hsmall hs.le).trans (by simpa only [pow_two] using hSq)
    apply (div_le_div_iff₀ hr hs).mpr
    linarith only [hprod]
  have hBudget : θ + (4 * t / s ^ (2 : ℕ)) * M ^ (2 : ℕ) + (2 / (L - s)) * M ^ (2 : ℕ) < 1 / s := by
    have hSum : (4 / r) * M ^ (2 : ℕ) + γ / r + (8 / r) * M ^ (2 : ℕ) =
        (12 * M ^ (2 : ℕ) + γ) / r := by ring
    have hHalf : (1 / 2) / s + (1 / 8) / s < 1 / s := by
      rw [← add_div]
      exact div_lt_div_of_pos_right (by norm_num) hs
    linarith only [hThreshold, hNear, hFar, hRlarge, hSum, hHalf]
  have hLPos : 0 < L - s := by linarith only [hL, ht]
  have hCut : F 0 < θ ∧ closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h := by
    refine ⟨lt_add_of_pos_right _ (div_pos hγ (pow_pos hr _)), ?_⟩
    dsimp only [θ]
    linarith only [hEntry]
  obtain ⟨b, z, W, hb, _, hd, hFar', hSign, hW, hPath, v, hv, hvM, hvE⟩ :=
    chargedIonicPhysical_reaches_nonrepulsive_contactShell m Y ν σ a q hσ hCharge
      ht c hY u hu htSmall hL hc hCut
      (fun b _ => ionicContactBudget_of_total_charge_bound m ν q a ht.le hLPos hBudget b)
  exact ⟨b, z, W, hb, hd, hFar', hSign, hW, hPath, v, hv, hvM, hvE⟩

end Isomerization
