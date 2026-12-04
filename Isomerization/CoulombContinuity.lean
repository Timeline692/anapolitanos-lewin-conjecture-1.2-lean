import Isomerization.CoulombBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped BigOperators

namespace Isomerization

/-- The repulsion between distinct labelled nuclei is continuous on the
collision-free configuration space. -/
theorem nuclearRepulsion_continuous (m : Molecule) :
    Continuous (nuclearRepulsion m) := by
  unfold nuclearRepulsion repulsionSum
  apply continuous_finset_sum
  intro a _
  apply continuous_finset_sum
  intro b _
  by_cases hab : a < b
  · simp only [hab, if_true, invDistance]
    have hpos (i : Fin m.nuclei) :
        Continuous (fun Y : Configuration m => Y.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hd := (hpos a).dist (hpos b)
    exact continuous_const.mul (hd.inv₀ fun Y => dist_ne_zero.mpr (Y.property.ne hab.ne))
  · simpa only [hab, if_false] using
      (continuous_const : Continuous (fun _ : Configuration m => (0 : ℝ)))

/-- Near-minimizers have a uniform kinetic bound at all nuclear positions.
To see this, compare with a fixed test state and subtract the same nuclear
repulsion from the trial upper bound and from the coercive lower bound. -/
theorem near_groundEnergy_kinetic_uniform (m : Molecule) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Configuration m) (ψ : Spinor m.electrons),
      testState ψ → energyForm m Y ψ < groundEnergy m Y + 1 → kineticEnergy ψ ≤ K := by
  obtain ⟨φ, hφ⟩ := testState_nonempty m.electrons
  obtain ⟨L, hLnonneg, hL⟩ := coulomb_form_uniform_lower m
  let K := 2 * (kineticEnergy φ + electronRepulsionEnergy φ + L + 1)
  have hK : 0 ≤ K := by
    dsimp only [K]
    linarith only [kineticEnergy_nonneg φ, electronRepulsionEnergy_nonneg φ, hLnonneg]
  refine ⟨K, hK, ?_⟩
  intro Y ψ hψ hnear
  have hA : 0 ≤ electronNuclearAttraction m Y φ := by
    unfold electronNuclearAttraction
    apply Finset.sum_nonneg
    intro s _
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun x =>
      mul_nonneg (inv_nonneg.mpr dist_nonneg) (sq_nonneg _))
  have htrial := groundEnergy_le_trial m Y hφ
  rw [energyForm_decomposition m Y hφ] at htrial
  dsimp only [K]
  linarith only [htrial, hA, hL Y ψ hψ, hnear]

/-- A uniform kinetic coefficient in a form perturbation estimate transfers
to the ground energy using the same global bound on near minimizers. -/
theorem groundEnergy_shift_bound (m : Molecule) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y Z : Configuration m) (η ρ : ℝ), 0 ≤ η →
      (∀ ψ : Spinor m.electrons, testState ψ →
        |energyForm m Y ψ - energyForm m Z ψ| ≤ η * kineticEnergy ψ + ρ) →
      |groundEnergy m Y - groundEnergy m Z| ≤ η * K + ρ := by
  obtain ⟨K, hK, hkin⟩ := near_groundEnergy_kinetic_uniform m
  refine ⟨K, hK, ?_⟩
  have compare (Y Z : Configuration m) (η ρ : ℝ) (hη : 0 ≤ η)
      (hshift : ∀ ψ : Spinor m.electrons, testState ψ →
        |energyForm m Y ψ - energyForm m Z ψ| ≤ η * kineticEnergy ψ + ρ) :
      groundEnergy m Y - groundEnergy m Z ≤ η * K + ρ := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    have heps : (0 : ℝ) < min 1 ε := lt_min (by norm_num) hε
    obtain ⟨ψ, hψ, hnear⟩ := exists_testState_near_groundEnergy m Z heps
    have hnearOne := hnear.trans_le (add_le_add_left (min_le_left 1 ε) (groundEnergy m Z))
    have hKψ := mul_le_mul_of_nonneg_left (hkin Z ψ hψ hnearOne) hη
    have hform := (le_abs_self (energyForm m Y ψ - energyForm m Z ψ)).trans (hshift ψ hψ)
    linarith only [groundEnergy_le_trial m Y hψ, hform, hKψ, hnear, min_le_right 1 ε]
  intro Y Z η ρ hη hshift
  refine abs_le.mpr ⟨?_, compare Y Z η ρ hη hshift⟩
  have hrev := compare Z Y η ρ hη (fun ψ hψ => by simpa only [abs_sub_comm] using hshift ψ hψ)
  linarith only [hrev]

/-- Uniform form perturbations with arbitrarily small kinetic coefficient
imply continuity of the variational ground energy. -/
theorem groundEnergy_continuous_of_form_shift (m : Molecule)
    (shift : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ (Y Z : Configuration m) (ψ : Spinor m.electrons), testState ψ →
        |energyForm m Y ψ - energyForm m Z ψ| ≤
          η * kineticEnergy ψ + M * dist Y.val Z.val +
            |nuclearRepulsion m Y - nuclearRepulsion m Z|) :
    Continuous (groundEnergy m) := by
  obtain ⟨K, hK, hbound⟩ := groundEnergy_shift_bound m
  rw [continuous_iff_continuousAt]
  intro Y₀
  have hrepAt := Metric.continuousAt_iff.mp
    (show ContinuousAt (nuclearRepulsion m) Y₀ from (nuclearRepulsion_continuous m).continuousAt)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let η := ε / 4 / (K + 1)
  have hη : 0 < η := by
    dsimp only [η]
    positivity
  obtain ⟨M, hM, hshift⟩ := shift η hη
  let d := ε / 4 / (M + 1)
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  obtain ⟨rε, hrε, hrepε⟩ := hrepAt (ε / 4) (by positivity)
  refine ⟨min rε d, lt_min hrε hd, ?_⟩
  intro Y hY
  have hYε : dist Y Y₀ < rε := hY.trans_le (min_le_left _ _)
  have hYd : dist Y Y₀ < d := hY.trans_le (min_le_right _ _)
  have hYn : |nuclearRepulsion m Y - nuclearRepulsion m Y₀| < ε / 4 := by
    simpa only [Real.dist_eq] using hrepε hYε
  have hkin : η * K ≤ ε / 4 := calc
    _ ≤ η * (K + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε / 4 := div_mul_cancel₀ _ (by linarith)
  have hdist : M * dist Y.val Y₀.val ≤ ε / 4 := calc
    _ ≤ M * d := mul_le_mul_of_nonneg_left hYd.le hM
    _ ≤ (M + 1) * d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le
    _ = ε / 4 := by rw [mul_comm, show d * (M + 1) = ε / 4 from
      div_mul_cancel₀ _ (by linarith)]
  have hE := hbound Y Y₀ η (M * dist Y.val Y₀.val +
    |nuclearRepulsion m Y - nuclearRepulsion m Y₀|) hη.le (fun ψ hψ => by
      simpa only [add_assoc] using hshift Y Y₀ ψ hψ)
  rw [Real.dist_eq]
  linarith only [hE, hkin, hdist, hYn, hε]

end Isomerization
