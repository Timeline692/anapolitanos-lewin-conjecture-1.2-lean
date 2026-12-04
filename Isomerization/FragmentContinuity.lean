import Isomerization.FragmentEnergy
import Isomerization.CoulombContinuity

/-! Transferring a form estimate to the variational ground energy at a
fixed fragment occupation. -/

open MeasureTheory

noncomputable section

namespace Isomerization

theorem fragmentElectronNuclearAttraction_nonneg (m : Molecule) (Y : Configuration m)
    (k : ℕ) (ψ : Spinor k) : 0 ≤ fragmentElectronNuclearAttraction m Y k ψ := by
  unfold fragmentElectronNuclearAttraction
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) <|
      integral_nonneg fun _ => mul_nonneg (inv_nonneg.mpr dist_nonneg) (sq_nonneg _)

/-- The kinetic bound for normalized near-minimizers is uniform in all
nuclear positions at a fixed occupation. -/
theorem near_fragmentGroundEnergy_kinetic_uniform (m : Molecule) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Configuration m) (ψ : Spinor k),
      testState ψ → fragmentEnergyForm m Y k ψ < fragmentGroundEnergy m Y k + 1 →
        kineticEnergy ψ ≤ K := by
  obtain ⟨φ, hφ⟩ := testState_nonempty k
  obtain ⟨C, hC, hbound⟩ := fragment_form_uniform_lower m
  let L := C * (k : ℝ) * (m.electrons : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let K := 2 * (kineticEnergy φ + electronRepulsionEnergy φ + L + 1)
  have hK : 0 ≤ K := by
    dsimp only [K]
    linarith only [kineticEnergy_nonneg φ, electronRepulsionEnergy_nonneg φ, hL]
  refine ⟨K, hK, fun Y ψ hψ hnear => ?_⟩
  have hupper := fragmentGroundEnergy_le_trial m Y hφ
  unfold fragmentEnergyForm at hupper
  have hlower : nuclearRepulsion m Y + (1 / 2 : ℝ) * kineticEnergy ψ - L ≤
      fragmentEnergyForm m Y k ψ :=
    hbound Y k ψ hψ
  dsimp only [K]
  linarith only [hupper, hlower, hnear, fragmentElectronNuclearAttraction_nonneg m Y k φ]

theorem fragmentGroundEnergy_shift_bound (m : Molecule) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y Z : Configuration m) (η ρ : ℝ), 0 ≤ η →
      (∀ ψ : Spinor k, testState ψ →
        |fragmentEnergyForm m Y k ψ - fragmentEnergyForm m Z k ψ| ≤ η * kineticEnergy ψ + ρ) →
      |fragmentGroundEnergy m Y k - fragmentGroundEnergy m Z k| ≤ η * K + ρ := by
  obtain ⟨K, hK, hkin⟩ := near_fragmentGroundEnergy_kinetic_uniform m k
  have compare (Y Z : Configuration m) (η ρ : ℝ) (hη : 0 ≤ η)
      (hshift : ∀ ψ : Spinor k, testState ψ →
        |fragmentEnergyForm m Y k ψ - fragmentEnergyForm m Z k ψ| ≤ η * kineticEnergy ψ + ρ) :
      fragmentGroundEnergy m Y k - fragmentGroundEnergy m Z k ≤ η * K + ρ := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨ψ, hψ, hnear⟩ := exists_trial_near_fragmentGroundEnergy m Z k
      (lt_min (by norm_num : (0 : ℝ) < 1) hε)
    have hnearOne := hnear.trans_le (add_le_add_left (min_le_left 1 ε) _)
    have hKψ := mul_le_mul_of_nonneg_left (hkin Z ψ hψ hnearOne) hη
    have hform := (le_abs_self (fragmentEnergyForm m Y k ψ -
      fragmentEnergyForm m Z k ψ)).trans (hshift ψ hψ)
    linarith only [fragmentGroundEnergy_le_trial m Y hψ, hform, hKψ, hnear, min_le_right 1 ε]
  refine ⟨K, hK, fun Y Z η ρ hη hshift => abs_le.mpr ⟨?_, compare Y Z η ρ hη hshift⟩⟩
  have hrev := compare Z Y η ρ hη (fun ψ hψ => by simpa only [abs_sub_comm] using hshift ψ hψ)
  linarith only [hrev]

/-- Uniform modulus of electronic energy under a shape displacement, with
the explicit variation of nuclear repulsion kept separate. -/
theorem fragmentGroundEnergy_uniform_form_modulus_of_form_shift
    (m : Molecule) (k : ℕ)
    (shift : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (Y Z : Configuration m) (ψ : Spinor k), testState ψ →
        |fragmentEnergyForm m Y k ψ - fragmentEnergyForm m Z k ψ| ≤
          η * kineticEnergy ψ + D * dist Y.val Z.val +
            |nuclearRepulsion m Y - nuclearRepulsion m Z|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y Z : Configuration m,
      |fragmentGroundEnergy m Y k - fragmentGroundEnergy m Z k| ≤
        ε + D * dist Y.val Z.val + |nuclearRepulsion m Y - nuclearRepulsion m Z| := by
  obtain ⟨K, hK, hbound⟩ := fragmentGroundEnergy_shift_bound m k
  let η := ε / (K + 1)
  have hden : 0 < K + 1 := by positivity
  have hη : 0 < η := div_pos hε hden
  have hηK : η * K ≤ ε := calc
    _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ _ hden.ne'
  obtain ⟨D, hD, hform⟩ := shift η hη
  refine ⟨D, hD, fun Y Z => ?_⟩
  have h := hbound Y Z η (D * dist Y.val Z.val +
      |nuclearRepulsion m Y - nuclearRepulsion m Z|) hη.le
    (fun ψ hψ => by simpa only [add_assoc] using hform Y Z ψ hψ)
  linarith only [h, hηK]

theorem fragmentGroundEnergy_continuous_of_form_shift (m : Molecule) (k : ℕ)
    (shift : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 ≤ D ∧
      ∀ (Y Z : Configuration m) (ψ : Spinor k), testState ψ →
        |fragmentEnergyForm m Y k ψ - fragmentEnergyForm m Z k ψ| ≤
          η * kineticEnergy ψ + D * dist Y.val Z.val +
            |nuclearRepulsion m Y - nuclearRepulsion m Z|) :
    Continuous (fun Y => fragmentGroundEnergy m Y k) := by
  rw [continuous_iff_continuousAt]
  intro Y₀
  have hrepAt := Metric.continuousAt_iff.mp
    (show ContinuousAt (nuclearRepulsion m) Y₀ from (nuclearRepulsion_continuous m).continuousAt)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  obtain ⟨D, hD, hbound⟩ :=
    fragmentGroundEnergy_uniform_form_modulus_of_form_shift m k shift hquarter
  let d := ε / 4 / (D + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨rε, hrε, hrepε⟩ := hrepAt (ε / 4) hquarter
  refine ⟨min rε d, lt_min hrε hd, ?_⟩
  intro Y hY
  have hYr := hY.trans_le (min_le_left _ _)
  have hYd := hY.trans_le (min_le_right _ _)
  have hYn : |nuclearRepulsion m Y - nuclearRepulsion m Y₀| < ε / 4 := by
    simpa only [Real.dist_eq] using hrepε hYr
  have hdist : D * dist Y.val Y₀.val ≤ ε / 4 := calc
    _ ≤ D * d := mul_le_mul_of_nonneg_left hYd.le hD
    _ ≤ (D + 1) * d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le
    _ = ε / 4 := by rw [mul_comm, show d * (D + 1) = ε / 4 from
      div_mul_cancel₀ _ (by linarith)]
  rw [Real.dist_eq]
  linarith only [hbound Y Y₀, hdist, hYn, hε]

end Isomerization
