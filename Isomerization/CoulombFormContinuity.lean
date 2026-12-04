import Isomerization.FragmentEnergy
import Isomerization.CoulombContinuity
import Isomerization.FragmentContinuity

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Isomerization

private theorem weighted_pair_shift
    (m : Molecule) (Y Z : Configuration m) {n : ℕ} {ψ : Spinor n} (hψ : testState ψ)
    {ε K : ℝ} (hK : 0 ≤ K)
    (spatialEstimate : ∀ (a b : Spatial) (u : Spatial → ℂ),
      ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ z, |invDistance z a - invDistance z b| * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        K * dist a b * (∫ z, ‖u z‖ ^ 2))
    (s : Spins n) (i : Fin n) (a : Fin m.nuclei) :
    |(∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) -
      (∫ x, invDistance (x i) (Z.val a) * ‖ψ s x‖ ^ 2)| ≤
      ε * electronKineticEnergy ψ s i +
        K * dist Y.val Z.val * (∫ x, ‖ψ s x‖ ^ 2) := by
  obtain ⟨hf, hc⟩ := hψ.2.1 s
  have hw : HasCompactSupport (fun x => ‖ψ s x‖ ^ 2) := hc.norm.mono fun _ => by simp
  have hY := integrable_weighted_electron_nucleus i (Y.val a) (hf.continuous.norm.pow 2) hw
  have hZ := integrable_weighted_electron_nucleus i (Z.val a) (hf.continuous.norm.pow 2) hw
  rw [← integral_sub hY hZ]
  apply abs_integral_le_integral_abs.trans
  have hwabs (x : Positions n) : |‖ψ s x‖ ^ 2| = ‖ψ s x‖ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  simp only [← sub_mul, abs_mul, hwabs]
  refine (lift_coulomb_shift_bound i (Y.val a) (Z.val a) ε
    (K * dist (Y.val a) (Z.val a))
    (fun u hu hs => spatialEstimate _ _ u (hu.of_le (by simp)) hs) hf hc).trans ?_
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist Y.val Z.val a) hK)
    (integral_nonneg fun _ => sq_nonneg _)

/-- The form difference at two fixed nuclear configurations is controlled
by an arbitrarily small kinetic coefficient and a uniform error proportional
to the nuclear displacement, apart from the explicit nuclear energy. -/
theorem fragment_form_shift_bound (m : Molecule) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y Z : Configuration m) (ψ : Spinor k),
      testState ψ →
      |fragmentEnergyForm m Y k ψ - fragmentEnergyForm m Z k ψ| ≤
        η * kineticEnergy ψ + D * dist Y.val Z.val +
          |nuclearRepulsion m Y - nuclearRepulsion m Z| := by
  have hN : 0 ≤ (m.electrons : ℝ) := Nat.cast_nonneg _
  let ε := η / ((m.electrons : ℝ) + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  have hsmall : ε * m.electrons ≤ η := by
    have hden : 0 < (m.electrons : ℝ) + 1 := by positivity
    rw [show ε * (m.electrons : ℝ) = η * m.electrons / ((m.electrons : ℝ) + 1) by
      simp only [ε, div_eq_mul_inv]; ring]
    apply (div_le_iff₀ hden).mpr
    linarith [mul_add η (m.electrons : ℝ) 1]
  obtain ⟨K, hK, hspatial⟩ := coulomb_shift_form_infinitesimal hε
  refine ⟨K * (k : ℝ) * m.electrons, by positivity, ?_⟩
  intro Y Z ψ hψ
  have hcharge : (∑ a, (m.charge a : ℝ)) = m.electrons := by simp [Molecule.electrons]
  let P (U : Configuration m) (s : Spins k)
      (i : Fin k) (a : Fin m.nuclei) : ℝ :=
    ∫ x, invDistance (x i) (U.val a) * ‖ψ s x‖ ^ 2
  let A := fragmentElectronNuclearAttraction m Y k ψ - fragmentElectronNuclearAttraction m Z k ψ
  have hA : |A| ≤ (ε * m.electrons) * kineticEnergy ψ +
      K * (k : ℝ) * m.electrons * dist Y.val Z.val := by
    have hsum : A = ∑ s, ∑ i, ∑ a, (m.charge a : ℝ) * (P Y s i a - P Z s i a) := by
      simp only [A, P, fragmentElectronNuclearAttraction, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ s, ∑ i, ∑ a, (m.charge a : ℝ) *
          (ε * electronKineticEnergy ψ s i +
            K * dist Y.val Z.val * (∫ x, ‖ψ s x‖ ^ 2)) := by
        apply Finset.sum_le_sum
        intro s _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro i _
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        exact mul_le_mul_of_nonneg_left (weighted_pair_shift m Y Z hψ hK hspatial s i a)
          (Nat.cast_nonneg _)
      _ = _ := by
        simp only [← Finset.sum_mul, hcharge, mul_add, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change (m.electrons : ℝ) * (ε * kineticEnergy ψ) +
          (k : ℝ) * m.electrons * (K * dist Y.val Z.val * mass ψ) = _
        rw [hψ.2.2, mul_one]
        ring
  unfold fragmentEnergyForm
  rw [show kineticEnergy ψ + nuclearRepulsion m Y + electronRepulsionEnergy ψ -
      fragmentElectronNuclearAttraction m Y k ψ -
      (kineticEnergy ψ + nuclearRepulsion m Z + electronRepulsionEnergy ψ -
      fragmentElectronNuclearAttraction m Z k ψ) = (nuclearRepulsion m Y - nuclearRepulsion m Z) - A by
    dsimp only [A]; ring]
  have htri : |(nuclearRepulsion m Y - nuclearRepulsion m Z) - A| ≤
      |nuclearRepulsion m Y - nuclearRepulsion m Z| + |A| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (nuclearRepulsion m Y - nuclearRepulsion m Z) 0 A
  linarith only [htri, hA, mul_le_mul_of_nonneg_right hsmall (kineticEnergy_nonneg ψ)]

theorem coulomb_form_shift_bound (m : Molecule) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y Z : Configuration m) (ψ : Spinor m.electrons),
      testState ψ →
      |energyForm m Y ψ - energyForm m Z ψ| ≤
        η * kineticEnergy ψ + D * dist Y.val Z.val +
          |nuclearRepulsion m Y - nuclearRepulsion m Z| := by
  obtain ⟨D, hD, h⟩ := fragment_form_shift_bound m m.electrons hη
  refine ⟨D, hD, fun Y Z ψ hψ => ?_⟩
  simpa only [fragmentEnergyForm_neutral m Y hψ, fragmentEnergyForm_neutral m Z hψ]
    using h Y Z ψ hψ

theorem fragmentGroundEnergy_continuous (m : Molecule) (k : ℕ) :
    Continuous (fun Y => fragmentGroundEnergy m Y k) :=
  fragmentGroundEnergy_continuous_of_form_shift m k
    (fun _ hη => fragment_form_shift_bound m k hη)

theorem fragmentGroundEnergy_uniform_form_modulus (m : Molecule) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y Z : Configuration m,
      |fragmentGroundEnergy m Y k - fragmentGroundEnergy m Z k| ≤
        ε + D * dist Y.val Z.val + |nuclearRepulsion m Y - nuclearRepulsion m Z| :=
  fragmentGroundEnergy_uniform_form_modulus_of_form_shift m k
    (fun _ hη => fragment_form_shift_bound m k hη) hε

/-- The variational Coulomb ground energy is continuous on the full
collision-free nuclear configuration space. -/
theorem groundEnergy_continuous (m : Molecule) : Continuous (groundEnergy m) :=
  groundEnergy_continuous_of_form_shift m (fun _ hη => coulomb_form_shift_bound m hη)

/-- Uniform shape perturbation estimate after separating the explicit
nuclear repulsion. The constants do not depend on the nuclear diameter. -/
theorem groundEnergy_uniform_form_modulus (m : Molecule) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y Z : Configuration m,
      |groundEnergy m Y - groundEnergy m Z| ≤
        ε + D * dist Y.val Z.val + |nuclearRepulsion m Y - nuclearRepulsion m Z| := by
  simpa only [fragmentGroundEnergy_neutral] using
    fragmentGroundEnergy_uniform_form_modulus m m.electrons hε

end Isomerization
