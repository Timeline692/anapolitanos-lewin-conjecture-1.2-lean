import Isomerization.CoulombFubini
import Isomerization.CoulombLowerBound
import Isomerization.CoulombSobolev

open Set MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

/-- Every nuclear attraction term is infinitesimally form bounded in the
kinetic energy of the corresponding electron, uniformly in nuclear position. -/
theorem electron_nucleus_form_infinitesimal {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i : Fin n) (a : Spatial) (f : Positions n → ℂ),
      ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, invDistance (x i) a * ‖f x‖ ^ 2) ≤
        ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
        C * (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := coulomb_form_infinitesimal hε
  refine ⟨C, hC, fun n i a f hf hc => ?_⟩
  exact lift_electron_nucleus_bound i a ε C
    (fun b u hu hs => hbound b u (hu.of_le (by simp)) hs) hf hc

/-- The corresponding bound for electron repulsion uses the same one-body
argument with the second electron frozen during each integration. -/
theorem electron_electron_form_infinitesimal {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (i j : Fin n) (f : Positions n → ℂ),
      i ≠ j → ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, invDistance (x i) (x j) * ‖f x‖ ^ 2) ≤
        ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
        C * (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := coulomb_form_infinitesimal hε
  refine ⟨C, hC, fun n i j f hij hf hc => ?_⟩
  exact lift_electron_electron_bound i j hij ε C
    (fun b u hu hs => hbound b u (hu.of_le (by simp)) hs) hf hc

/-- Uniform coercive lower bound of the normalized form. Retaining half the
kinetic term gives control of near minimizers in the kinetic norm. -/
theorem coulomb_form_uniform_lower (m : Molecule) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (Y : Configuration m) (ψ : Spinor m.electrons),
      testState ψ → nuclearRepulsion m Y + (1 / 2 : ℝ) * kineticEnergy ψ - L ≤ energyForm m Y ψ := by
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
  refine ⟨C * (m.electrons : ℝ) ^ 2, by positivity, ?_⟩
  intro Y ψ hψ
  have h := energyForm_lower_of_coordinate_estimate m Y hψ
    (fun s i a => hbound m.electrons i (Y.val a) (ψ s) (hψ.2.1 s).1 (hψ.2.1 s).2)
  have hkin := mul_le_mul_of_nonneg_right
    (show (1 / 2 : ℝ) ≤ 1 - ε * m.electrons by linarith) (kineticEnergy_nonneg ψ)
  linarith only [h, hkin]

theorem coulomb_trial_energies_bddBelow (m : Molecule) (Y : Configuration m) :
    BddBelow (energyForm m Y '' {ψ | testState ψ}) := by
  obtain ⟨L, _, hL⟩ := coulomb_form_uniform_lower m
  refine ⟨nuclearRepulsion m Y - L, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  linarith only [hL Y ψ hψ, kineticEnergy_nonneg ψ]

theorem groundEnergy_le_trial (m : Molecule) (Y : Configuration m)
    {ψ : Spinor m.electrons} (hψ : testState ψ) :
    groundEnergy m Y ≤ energyForm m Y ψ :=
  csInf_le (coulomb_trial_energies_bddBelow m Y) ⟨ψ, hψ, rfl⟩

theorem exists_testState_near_groundEnergy (m : Molecule) (Y : Configuration m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : Spinor m.electrons, testState ψ ∧ energyForm m Y ψ < groundEnergy m Y + δ := by
  have hlt : groundEnergy m Y < groundEnergy m Y + δ := lt_add_of_pos_right _ hδ
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hψE⟩ :=
    exists_lt_of_csInf_lt (coulomb_trial_energies_nonempty m Y) hlt
  exact ⟨ψ, hψ, hψE⟩

theorem coulomb_energy_uniform_nuclear_lower (m : Molecule) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ Y : Configuration m, nuclearRepulsion m Y - L ≤ groundEnergy m Y := by
  obtain ⟨L, hLnonneg, hL⟩ := coulomb_form_uniform_lower m
  refine ⟨L, hLnonneg, fun Y => le_csInf (coulomb_trial_energies_nonempty m Y) ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  linarith only [hL Y ψ hψ, kineticEnergy_nonneg ψ]

/-- Every finite energy sublevel of the Coulomb variational energy has a
uniform minimum internuclear distance. -/
theorem coulomb_sublevel_nuclear_separation (m : Molecule) (c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y, groundEnergy m Y ≤ c →
      ∀ a b, a ≠ b → δ ≤ dist (Y.val a) (Y.val b) := by
  obtain ⟨L, _, hL⟩ := coulomb_energy_uniform_nuclear_lower m
  exact nuclear_separation_of_energy_bound (c := c) (L := L) m fun Y =>
    (sub_le_iff_le_add.mp (hL Y))

end Isomerization
