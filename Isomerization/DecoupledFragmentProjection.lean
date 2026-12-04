import Isomerization.CoulombGroundProjection
import Isomerization.DecoupledFragmentEnergy

open MeasureTheory Filter
open scoped ContDiff ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The squared mass of a frozen fragment slice outside the isolated
physical ground eigenspace. -/
def fragmentSliceProjectionDefect (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : S.card ≤ m.electrons) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) : ℝ :=
  let f := formEmbedding S.card (formCoreToClosure S.card (fermionCoreOfSlice S ψ hψ t y (hanti t y)))
  ‖f‖ ^ 2 - ‖coulombGroundProjection m Y hnZ f‖ ^ 2

def integratedFragmentProjectionDefect (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : S.card ≤ m.electrons) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)) (g : ℝ) : ℝ≥0∞ :=
  ∑ t : Spins (n - S.card), ∫⁻ y : Positions (n - S.card),
    ENNReal.ofReal (g * fragmentSliceProjectionDefect m Y S hnZ ψ hψ hanti t y)

/-- The isolated spectral gap controls the integrated projection defect of
the corresponding family of frozen slices. -/
theorem exists_restrictedFragmentEnergy_ge_integratedProjectionDefect (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : S.card ≤ m.electrons) :
    ∃ g > 0, ∀ (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
      (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)),
      integratedFragmentProjectionDefect m Y S hnZ ψ hψ hanti g ≤
      ENNReal.ofReal (restrictedFragmentEnergy m Y S ψ - fragmentGroundEnergy m Y S.card * mass ψ) := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundProjectionGap_of_le_charge m Y hnZ
  refine ⟨g, hg, fun ψ hψ hanti => ?_⟩
  let E := fragmentGroundEnergy m Y S.card
  let e (t : Spins (n - S.card)) (y : Positions (n - S.card)) :=
    unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y) -
      E * mass (sliceClusterSpinor S ψ t y)
  have he (t : Spins (n - S.card)) : Integrable (e t) :=
    (integrable_sliceClusterSpinor_energy m Y S ψ hψ t).sub
      ((integrable_sliceClusterSpinor_mass S ψ hψ t).const_mul E)
  have he₀ (t : Spins (n - S.card)) (y : Positions (n - S.card)) : 0 ≤ e t y :=
    sub_nonneg.mpr (rawFragmentEnergy_ge_ground_mul_mass m Y (fermionCoreOfSlice S ψ hψ t y (hanti t y)))
  have hpoint (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
      g * fragmentSliceProjectionDefect m Y S hnZ ψ hψ hanti t y ≤ e t y := by
    have h := hgap (formCoreToClosure S.card (fermionCoreOfSlice S ψ hψ t y (hanti t y)))
    rw [closedFragmentEnergyForm_core, closedMass_core] at h
    exact h
  have heq : (∑ t : Spins (n - S.card), ∫ y, e t y) =
      restrictedFragmentEnergy m Y S ψ - E * mass ψ := by
    rw [restrictedFragmentEnergy_eq_integral_slices m Y S ψ hψ,
      mass_eq_integral_slices S ψ hψ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_const_mul, ← integral_sub (integrable_sliceClusterSpinor_energy m Y S ψ hψ t)
      ((integrable_sliceClusterSpinor_mass S ψ hψ t).const_mul E)]
  rw [← heq, ENNReal.ofReal_sum_of_nonneg fun t _ => integral_nonneg (he₀ t)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (he t) (.of_forall (he₀ t))]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hpoint t y)

/-- The sum of the two actual fragment projection defects is controlled by
the decoupled energy excess at any occupations through neutrality. -/
theorem exists_decoupledTwoFragmentEnergy_ge_integratedProjectionDefects (m₁ : Molecule)
    (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : (Sᶜ : Finset (Fin n)).card ≤ m₂.electrons) :
    ∃ g₁ > 0, ∃ g₂ > 0, ∀ (ψ : Spinor n)
      (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
      (hanti₁ : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
      (hanti₂ : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)),
      integratedFragmentProjectionDefect m₁ Y₁ S hZ₁ ψ hψ hanti₁ g₁ +
        integratedFragmentProjectionDefect m₂ Y₂ Sᶜ hZ₂ ψ hψ hanti₂ g₂ ≤
      ENNReal.ofReal (decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ -
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (Sᶜ : Finset (Fin n)).card) * mass ψ) := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_restrictedFragmentEnergy_ge_integratedProjectionDefect m₁ Y₁ S hZ₁
  obtain ⟨g₂, hg₂, h₂⟩ := exists_restrictedFragmentEnergy_ge_integratedProjectionDefect m₂ Y₂ Sᶜ hZ₂
  refine ⟨g₁, hg₁, g₂, hg₂, fun ψ hψ hanti₁ hanti₂ =>
    (add_le_add (h₁ ψ hψ hanti₁) (h₂ ψ hψ hanti₂)).trans_eq ?_⟩
  have h1 : fragmentGroundEnergy m₁ Y₁ S.card * mass ψ ≤ restrictedFragmentEnergy m₁ Y₁ S ψ :=
    restrictedFragmentEnergy_ge m₁ Y₁ S ψ hψ hanti₁
  have h2 : fragmentGroundEnergy m₂ Y₂ (Sᶜ : Finset (Fin n)).card * mass ψ ≤ restrictedFragmentEnergy m₂ Y₂ Sᶜ ψ :=
    restrictedFragmentEnergy_ge m₂ Y₂ Sᶜ ψ hψ hanti₂
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  congr 1
  unfold decoupledTwoFragmentEnergy
  ring

end Isomerization
