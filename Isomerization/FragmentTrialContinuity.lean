import Isomerization.CoulombFormContinuity
import Isomerization.FragmentMonotonicity
import Isomerization.FragmentTranslation

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

theorem continuous_fragmentEnergyForm_testState (m : Molecule) {k : ℕ}
    {ψ : Spinor k} (hψ : testState ψ) : Continuous (fun Y => fragmentEnergyForm m Y k ψ) := by
  rw [Metric.continuous_iff]
  intro Y ε hε
  let K := kineticEnergy ψ
  have hK : 0 ≤ K := kineticEnergy_nonneg ψ
  let η := ε / 4 / (K + 1)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨D, hD, hshift⟩ := fragment_form_shift_bound m k hη
  obtain ⟨r, hr, hrep⟩ := Metric.continuous_iff.mp (nuclearRepulsion_continuous m) Y (ε / 4) (by positivity)
  let d := ε / 4 / (D + 1)
  have hd : 0 < d := div_pos (by positivity) (by positivity)
  refine ⟨min r d, lt_min hr hd, ?_⟩
  intro Z hdist
  have hηK : η * K ≤ ε / 4 := calc
    _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = _ := div_mul_cancel₀ _ (by positivity)
  have hZd : dist Z Y ≤ d := hdist.le.trans (min_le_right _ _)
  have hDdist : D * dist Z.val Y.val ≤ ε / 4 := by
    change D * dist Z Y ≤ ε / 4
    calc
      _ ≤ D * d := mul_le_mul_of_nonneg_left hZd hD
      _ ≤ (D + 1) * d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have hrZ := hrep Z (hdist.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at hrZ ⊢
  linarith only [hshift Z Y ψ hψ, hηK, hDdist, hrZ, hε]

/-- For a fixed occupation and accuracy, one radius suffices for smooth
variational trials throughout a compact family of nuclear configurations. -/
theorem exists_uniform_fragment_trial_radius_on_compact (m : Molecule)
    {K : Set (Configuration m)} (hK : IsCompact K) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y ∈ K, ∃ ψ : Spinor k, testState ψ ∧
      fragmentEnergyForm m Y k ψ < fragmentGroundEnergy m Y k + ε ∧
      ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ B := by
  classical
  choose ψ hψ hE using fun q : K => exists_trial_near_fragmentGroundEnergy m q.val k hε
  choose R hR hSupport using fun q : K => exists_core_support_radius (hψ q)
  let U (q : K) := {Y : Configuration m | fragmentEnergyForm m Y k (ψ q) <
    fragmentGroundEnergy m Y k + ε}
  have hU (q : K) : IsOpen (U q) :=
    isOpen_lt (continuous_fragmentEnergyForm_testState m (hψ q))
      ((fragmentGroundEnergy_continuous m k).add continuous_const)
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover U hU fun Y hY => mem_iUnion.mpr ⟨⟨Y, hY⟩, hE ⟨Y, hY⟩⟩
  let B := ∑ q ∈ J, R q
  refine ⟨B, Finset.sum_nonneg fun q _ => hR q, ?_⟩
  intro Y hY
  obtain ⟨q, hq, hqY⟩ := mem_iUnion₂.mp (hJ hY)
  refine ⟨ψ q, hψ q, hqY, fun s x hx i => (hSupport q s x hx i).trans ?_⟩
  exact Finset.single_le_sum (fun a _ => hR a) hq

theorem translateSpinor_support_le {k : ℕ} {ψ : Spinor k} {B : ℝ} (c : Spatial)
    (hψ : ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) :
    ∀ s x, translateSpinor c ψ s x ≠ 0 → ∀ i, dist (x i) c ≤ B := by
  intro s x hs i
  rw [dist_eq_norm, sub_eq_add_neg]
  exact hψ s (x + fun _ => -c) hs i

end Isomerization
