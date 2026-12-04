import Isomerization.CoulombIntegrability
import Isomerization.TestStates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators

namespace Isomerization

noncomputable section

def electronKineticEnergy {n : ℕ} (ψ : Spinor n) (s : Spins n) (i : Fin n) : ℝ :=
  ∫ x, ∑ k : Fin 3, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2

def kineticEnergy {n : ℕ} (ψ : Spinor n) : ℝ :=
  ∑ s, ∑ i, electronKineticEnergy ψ s i

def nuclearRepulsion (m : Molecule) (Y : Configuration m) : ℝ :=
  repulsionSum (fun a => (m.charge a : ℝ)) Y.val

def electronRepulsionEnergy {n : ℕ} (ψ : Spinor n) : ℝ :=
  ∑ s, ∫ x, repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2

def electronNuclearAttraction (m : Molecule) (Y : Configuration m)
    (ψ : Spinor m.electrons) : ℝ :=
  ∑ s, ∑ i, ∑ a, (m.charge a : ℝ) * (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)

private theorem repulsionSum_nonneg {n : ℕ} (q : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i)
    (x : Positions n) : 0 ≤ repulsionSum q x := by
  unfold repulsionSum
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (mul_nonneg (hq i) (hq j)) (inv_nonneg.mpr dist_nonneg)
  · exact le_rfl

theorem nuclearRepulsion_nonneg (m : Molecule) (Y : Configuration m) :
    0 ≤ nuclearRepulsion m Y :=
  repulsionSum_nonneg _ (fun _ => Nat.cast_nonneg _) _

theorem kineticEnergy_nonneg {n : ℕ} (ψ : Spinor n) : 0 ≤ kineticEnergy ψ := by
  unfold kineticEnergy electronKineticEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem electronRepulsionEnergy_nonneg {n : ℕ} (ψ : Spinor n) :
    0 ≤ electronRepulsionEnergy ψ := by
  unfold electronRepulsionEnergy
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (repulsionSum_nonneg _ (fun _ => zero_le_one) _) (sq_nonneg _)

private theorem integrable_electronRepulsion_weight {n : ℕ} {g : Positions n → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => repulsionSum (fun _ => 1) x * g x) := by
  simp only [repulsionSum, Finset.sum_mul]
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro j _
  by_cases hij : i < j
  · simpa [hij] using integrable_weighted_electron_electron i j hg hc
  · simp [hij]

/-- Expand the normalized Coulomb form into its kinetic, nuclear repulsive,
electronic repulsive and attractive expectations. -/
theorem energyForm_decomposition (m : Molecule) (Y : Configuration m)
    {ψ : Spinor m.electrons} (hψ : testState ψ) :
    energyForm m Y ψ =
      kineticEnergy ψ + nuclearRepulsion m Y +
        electronRepulsionEnergy ψ - electronNuclearAttraction m Y ψ := by
  have hspin (s : Spins m.electrons) :
      (∫ x, (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
        potential m Y x * ‖ψ s x‖ ^ 2) =
      (∑ i, electronKineticEnergy ψ s i) +
        nuclearRepulsion m Y * (∫ x, ‖ψ s x‖ ^ 2) +
        (∫ x, repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2) -
        (∑ i, ∑ a, (m.charge a : ℝ) *
          (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)) := by
    obtain ⟨hs, hc⟩ := hψ.2.1 s
    let w : Positions m.electrons → ℝ := fun x => ‖ψ s x‖ ^ 2
    have hw : Continuous w := hs.continuous.norm.pow 2
    have hws : HasCompactSupport w := hc.norm.mono fun _ => by simp [w]
    have hmass : Integrable w := hw.integrable_of_hasCompactSupport hws
    have hrep := integrable_electronRepulsion_weight hw hws
    have hkin (i : Fin m.electrons) :
        Integrable (fun x => ∑ k : Fin 3, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) := by
      apply integrable_finset_sum
      intro k _
      exact continuous_compact_mass_integrable
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ (coordinateDirection i k))
    have hatt (i : Fin m.electrons) (a : Fin m.nuclei) :
        Integrable (fun x => (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * w x)) :=
      (integrable_weighted_electron_nucleus i (Y.val a) hw hws).const_mul _
    have hatt_sum (i : Fin m.electrons) :
        Integrable (fun x => ∑ a, (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * w x)) :=
      integrable_finset_sum _ fun a _ => hatt i a
    have hAttIntegral :
        (∫ x, ∑ i, ∑ a, (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * w x)) =
          ∑ i, ∑ a, (m.charge a : ℝ) *
            (∫ x, invDistance (x i) (Y.val a) * w x) := by
      rw [integral_finset_sum _ (fun i _ => hatt_sum i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finset_sum _ (fun a _ => hatt i a)]
      simp only [integral_const_mul]
    change (∫ x, (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
        potential m Y x * w x) = _
    rw [integral_add (integrable_finset_sum _ (fun i _ => hkin i))
      (integrable_potential_weight m Y hw hws),
      integral_finset_sum _ (fun i _ => hkin i)]
    simp only [potential, nuclearRepulsion, sub_mul, add_mul, Finset.sum_mul, mul_assoc]
    have hNR := hmass.const_mul (repulsionSum (fun a => (m.charge a : ℝ)) Y.val)
    have hdiff := integral_sub (hNR.add hrep)
      (integrable_finset_sum Finset.univ (fun i _ => hatt_sum i))
    simp only [Pi.add_apply] at hdiff
    rw [hdiff, integral_add hNR hrep, integral_const_mul, hAttIntegral]
    unfold electronKineticEnergy
    ring
  unfold energyForm
  simp_rw [hspin, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change kineticEnergy ψ + nuclearRepulsion m Y * mass ψ +
      electronRepulsionEnergy ψ - electronNuclearAttraction m Y ψ = _
  rw [hψ.2.2, mul_one]

/-- The many-electron lower bound obtained by summing a single-pair
Coulomb form estimate. The additive cost is paid once per electron and
per unit of nuclear charge. -/
theorem energyForm_lower_of_coordinate_estimate (m : Molecule) (Y : Configuration m)
    {ε C : ℝ} {ψ : Spinor m.electrons} (hψ : testState ψ)
    (estimate : ∀ (s : Spins m.electrons) (i : Fin m.electrons) (a : Fin m.nuclei),
      (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) ≤
        ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    nuclearRepulsion m Y + (1 - ε * m.electrons) * kineticEnergy ψ -
      C * (m.electrons : ℝ) ^ 2 ≤ energyForm m Y ψ := by
  have hcharge : (∑ a, (m.charge a : ℝ)) = m.electrons := by
    simp only [Molecule.electrons, Nat.cast_sum]
  have hspin (s : Spins m.electrons) :
      (∑ i, ∑ a, (m.charge a : ℝ) *
        (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)) ≤
      (ε * m.electrons) * (∑ i, electronKineticEnergy ψ s i) +
        (C * (m.electrons : ℝ) ^ 2) * (∫ x, ‖ψ s x‖ ^ 2) := by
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
  have hAtt : electronNuclearAttraction m Y ψ ≤
      (ε * m.electrons) * kineticEnergy ψ + C * (m.electrons : ℝ) ^ 2 := by
    unfold electronNuclearAttraction
    calc
      _ ≤ ∑ s, ((ε * m.electrons) * (∑ i, electronKineticEnergy ψ s i) +
            (C * (m.electrons : ℝ) ^ 2) * (∫ x, ‖ψ s x‖ ^ 2)) :=
        Finset.sum_le_sum fun s _ => hspin s
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        change _ * kineticEnergy ψ + _ * mass ψ = _
        rw [hψ.2.2, mul_one]
  calc
    _ = kineticEnergy ψ + nuclearRepulsion m Y -
        ((ε * m.electrons) * kineticEnergy ψ + C * (m.electrons : ℝ) ^ 2) := by ring
    _ ≤ energyForm m Y ψ := by
      rw [energyForm_decomposition m Y hψ]
      linarith only [hAtt, electronRepulsionEnergy_nonneg ψ]

/-- Semiboundedness of the trial-energy set, given a uniform bound on
the attractive pair terms with a sufficiently small kinetic coefficient. -/
theorem coulomb_trial_energies_lowerBound_of_coordinate_estimate
    (m : Molecule) (Y : Configuration m) {ε C : ℝ}
    (hε : ε * m.electrons ≤ 1)
    (estimate : ∀ (ψ : Spinor m.electrons), testState ψ →
      ∀ (s : Spins m.electrons) (i : Fin m.electrons) (a : Fin m.nuclei),
        (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) ≤
          ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    nuclearRepulsion m Y - C * (m.electrons : ℝ) ^ 2 ∈
      lowerBounds (energyForm m Y '' {ψ | testState ψ}) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have h := energyForm_lower_of_coordinate_estimate m Y hψ (estimate ψ hψ)
  exact (sub_le_sub_right
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hε) (kineticEnergy_nonneg ψ))) _).trans h

theorem coulomb_trial_energies_bddBelow_of_coordinate_estimate
    (m : Molecule) (Y : Configuration m) {ε C : ℝ}
    (hε : ε * m.electrons ≤ 1)
    (estimate : ∀ (ψ : Spinor m.electrons), testState ψ →
      ∀ (s : Spins m.electrons) (i : Fin m.electrons) (a : Fin m.nuclei),
        (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) ≤
          ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    BddBelow (energyForm m Y '' {ψ | testState ψ}) :=
  ⟨_, coulomb_trial_energies_lowerBound_of_coordinate_estimate m Y hε estimate⟩

theorem groundEnergy_lower_of_coordinate_estimate
    (m : Molecule) (Y : Configuration m) {ε C : ℝ}
    (hε : ε * m.electrons ≤ 1)
    (estimate : ∀ (ψ : Spinor m.electrons), testState ψ →
      ∀ (s : Spins m.electrons) (i : Fin m.electrons) (a : Fin m.nuclei),
        (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) ≤
          ε * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    nuclearRepulsion m Y - C * (m.electrons : ℝ) ^ 2 ≤ groundEnergy m Y :=
  le_csInf (coulomb_trial_energies_nonempty m Y)
    (coulomb_trial_energies_lowerBound_of_coordinate_estimate m Y hε estimate)

end

end Isomerization
