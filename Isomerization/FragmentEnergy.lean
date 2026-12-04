import Isomerization.CoulombBounds

/-! Variational energies for isolated fragments with arbitrary electron
counts. The parameter k is the occupation. The total nuclear charge is
the neutral occupation. -/

open Set MeasureTheory
open scoped BigOperators

noncomputable section

namespace Isomerization

def fragmentElectronNuclearAttraction (m : Molecule) (Y : Configuration m)
    (k : ℕ) (ψ : Spinor k) : ℝ :=
  ∑ s, ∑ i, ∑ a, (m.charge a : ℝ) *
    (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)

def fragmentEnergyForm (m : Molecule) (Y : Configuration m) (k : ℕ) (ψ : Spinor k) : ℝ :=
  kineticEnergy ψ + nuclearRepulsion m Y + electronRepulsionEnergy ψ -
    fragmentElectronNuclearAttraction m Y k ψ

def fragmentGroundEnergy (m : Molecule) (Y : Configuration m) (k : ℕ) : ℝ :=
  sInf (fragmentEnergyForm m Y k '' {ψ | testState ψ})

theorem fragmentEnergyForm_neutral (m : Molecule) (Y : Configuration m)
    {ψ : Spinor m.electrons} (hψ : testState ψ) :
    fragmentEnergyForm m Y m.electrons ψ = energyForm m Y ψ := by
  rw [energyForm_decomposition m Y hψ]
  rfl

theorem fragmentGroundEnergy_neutral (m : Molecule) (Y : Configuration m) :
    fragmentGroundEnergy m Y m.electrons = groundEnergy m Y := by
  unfold fragmentGroundEnergy groundEnergy
  congr 1
  ext e
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, (fragmentEnergyForm_neutral m Y hψ).symm⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, fragmentEnergyForm_neutral m Y hψ⟩

theorem fragmentTrialEnergies_nonempty (m : Molecule) (Y : Configuration m) (k : ℕ) :
    (fragmentEnergyForm m Y k '' {ψ | testState ψ}).Nonempty :=
  (testState_nonempty k).image (fragmentEnergyForm m Y k)

theorem fragmentEnergyForm_lower_of_coordinate_estimate (m : Molecule) (Y : Configuration m)
    {k : ℕ} {ε C : ℝ} {ψ : Spinor k} (hψ : testState ψ)
    (estimate : ∀ (s : Spins k) (i : Fin k) (a : Fin m.nuclei),
      (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) ≤
        ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    nuclearRepulsion m Y + (1 - ε * m.electrons) * kineticEnergy ψ -
      C * (k : ℝ) * (m.electrons : ℝ) ≤ fragmentEnergyForm m Y k ψ := by
  have hcharge : (∑ a, (m.charge a : ℝ)) = m.electrons := by
    simp only [Molecule.electrons, Nat.cast_sum]
  have hspin (s : Spins k) :
      (∑ i, ∑ a, (m.charge a : ℝ) *
        (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)) ≤
      (ε * m.electrons) * (∑ i, electronKineticEnergy ψ s i) +
        (C * (k : ℝ) * (m.electrons : ℝ)) * (∫ x, ‖ψ s x‖ ^ 2) := by
    calc
      _ ≤ ∑ i, ∑ a, (m.charge a : ℝ) *
          (ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (estimate s i a) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [← Finset.sum_mul, hcharge, mul_add, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hAtt : fragmentElectronNuclearAttraction m Y k ψ ≤
      (ε * m.electrons) * kineticEnergy ψ + C * (k : ℝ) * (m.electrons : ℝ) := by
    unfold fragmentElectronNuclearAttraction
    calc
      _ ≤ ∑ s, ((ε * m.electrons) * (∑ i, electronKineticEnergy ψ s i) +
            (C * (k : ℝ) * (m.electrons : ℝ)) * (∫ x, ‖ψ s x‖ ^ 2)) :=
        Finset.sum_le_sum fun s _ => hspin s
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        change _ * kineticEnergy ψ + _ * mass ψ = _
        rw [hψ.2.2, mul_one]
  unfold fragmentEnergyForm
  linarith only [hAtt, electronRepulsionEnergy_nonneg ψ]

/-- The same lower-bound constant works for every occupation and shape of
the fragment. The additive cost is proportional to the occupation times
the nuclear charge. -/
theorem fragment_form_uniform_lower (m : Molecule) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (k : ℕ) (ψ : Spinor k),
      testState ψ → nuclearRepulsion m Y + (1 / 2 : ℝ) * kineticEnergy ψ -
        C * (k : ℝ) * (m.electrons : ℝ) ≤ fragmentEnergyForm m Y k ψ := by
  let ε := (2 * ((m.electrons : ℝ) + 1))⁻¹
  have hN : 0 ≤ (m.electrons : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < 2 * ((m.electrons : ℝ) + 1) := by positivity
  have hε : 0 < ε := inv_pos.mpr hpos
  have hsmall : ε * m.electrons ≤ 1 / 2 := by
    rw [show ε * (m.electrons : ℝ) = (m.electrons : ℝ) /
      (2 * ((m.electrons : ℝ) + 1)) by simp [ε, div_eq_mul_inv, mul_comm]]
    apply (div_le_iff₀ hpos).mpr
    ring_nf
    linarith
  obtain ⟨C, hC, hbound⟩ := electron_nucleus_form_infinitesimal hε
  refine ⟨C, hC, fun Y k ψ hψ => ?_⟩
  have h := fragmentEnergyForm_lower_of_coordinate_estimate m Y hψ
    (fun s i a => hbound k i (Y.val a) (ψ s) (hψ.2.1 s).1 (hψ.2.1 s).2)
  have hkin := mul_le_mul_of_nonneg_right
    (show (1 / 2 : ℝ) ≤ 1 - ε * m.electrons by linarith) (kineticEnergy_nonneg ψ)
  linarith only [h, hkin]

theorem fragmentTrialEnergies_bddBelow (m : Molecule) (Y : Configuration m) (k : ℕ) :
    BddBelow (fragmentEnergyForm m Y k '' {ψ | testState ψ}) := by
  obtain ⟨C, _, hC⟩ := fragment_form_uniform_lower m
  refine ⟨nuclearRepulsion m Y - C * (k : ℝ) * (m.electrons : ℝ), ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  linarith only [hC Y k ψ hψ, kineticEnergy_nonneg ψ]

theorem fragmentGroundEnergy_le_trial (m : Molecule) (Y : Configuration m)
    {k : ℕ} {ψ : Spinor k} (hψ : testState ψ) :
    fragmentGroundEnergy m Y k ≤ fragmentEnergyForm m Y k ψ :=
  csInf_le (fragmentTrialEnergies_bddBelow m Y k) ⟨ψ, hψ, rfl⟩

theorem exists_trial_near_fragmentGroundEnergy (m : Molecule) (Y : Configuration m)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Spinor k, testState ψ ∧ fragmentEnergyForm m Y k ψ < fragmentGroundEnergy m Y k + δ := by
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hψE⟩ := exists_lt_of_csInf_lt (fragmentTrialEnergies_nonempty m Y k)
    (lt_add_of_pos_right (fragmentGroundEnergy m Y k) hδ)
  exact ⟨ψ, hψ, hψE⟩

theorem fragmentGroundEnergy_uniform_lower (m : Molecule) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (k : ℕ),
      nuclearRepulsion m Y - C * (k : ℝ) * (m.electrons : ℝ) ≤ fragmentGroundEnergy m Y k := by
  obtain ⟨C, hC, hbound⟩ := fragment_form_uniform_lower m
  refine ⟨C, hC, fun Y k => le_csInf (fragmentTrialEnergies_nonempty m Y k) ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  linarith only [hbound Y k ψ hψ, kineticEnergy_nonneg ψ]

theorem fragmentEnergyForm_vacuum (m : Molecule) (Y : Configuration m) (ψ : Spinor 0) :
    fragmentEnergyForm m Y 0 ψ = nuclearRepulsion m Y := by
  simp [fragmentEnergyForm, kineticEnergy, electronRepulsionEnergy,
    fragmentElectronNuclearAttraction, repulsionSum]

theorem fragmentGroundEnergy_vacuum (m : Molecule) (Y : Configuration m) :
    fragmentGroundEnergy m Y 0 = nuclearRepulsion m Y := by
  refine le_antisymm ?_ (le_csInf (fragmentTrialEnergies_nonempty m Y 0) ?_)
  · obtain ⟨ψ, hψ⟩ := testState_nonempty 0
    exact (fragmentGroundEnergy_le_trial m Y hψ).trans_eq (fragmentEnergyForm_vacuum m Y ψ)
  · rintro _ ⟨ψ, _, rfl⟩
    rw [fragmentEnergyForm_vacuum]

end Isomerization
