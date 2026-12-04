import Isomerization.ClosedExteriorGap
import Isomerization.ClosedJetIntegrals
import Isomerization.GroundSpectralGap
import Isomerization.WeightedCoreEnergy

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

section WeightedGradient

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {D : ℝ}
  (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)

private def closedWeightedGradientEntry (u : sobolevGraphClosure n) (s : Spins n)
    (i : Fin n) (j : Fin 3) : SpinorL2 n :=
  scalarMultiplierL2 (fun x => fderiv ℝ f x (coordinateDirection i j))
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (fun x => hD x i j) (u.val (s, none))

/-- The squared L² norm of the state multiplied coordinatewise by the gradient of the weight. -/
def closedWeightedGradientEnergy (u : sobolevGraphClosure n) : ℝ :=
  ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ‖closedWeightedGradientEntry f hf hD u s i j‖ ^ 2

theorem continuous_closedWeightedGradientEnergy :
    Continuous (closedWeightedGradientEnergy f hf hD) := by
  unfold closedWeightedGradientEnergy
  refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_
  have hMass : Continuous (fun u : sobolevGraphClosure n => u.val (s, none)) :=
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, none)).comp continuous_subtype_val
  unfold closedWeightedGradientEntry
  exact ((ContinuousLinearMap.continuous _).comp hMass).norm.pow 2

private theorem closedWeightedGradientEntry_integral (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    Integrable (fun x => (fderiv ℝ f x (coordinateDirection i j)) ^ 2 * ‖u.val (s, none) x‖ ^ 2) ∧
      ‖closedWeightedGradientEntry f hf hD u s i j‖ ^ 2 =
        ∫ x, (fderiv ℝ f x (coordinateDirection i j)) ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
  let df (x : Positions n) := fderiv ℝ f x (coordinateDirection i j)
  let hdf : Continuous df := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let g := closedWeightedGradientEntry f hf hD u s i j
  have hg : (g : Positions n → ℂ) =ᵐ[volume] fun x => df x • u.val (s, none) x :=
    scalarMultiplierL2_ae df hdf (fun x => hD x i j) (u.val (s, none))
  have heq : (fun x => ‖g x‖ ^ 2) =ᵐ[volume] fun x => df x ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
    filter_upwards [hg] with x hx
    rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact ⟨(spinorL2_integrable_norm_sq g).congr heq,
    (spinorL2_norm_sq_eq_integral g).trans (integral_congr_ae heq)⟩

include hf hD in
theorem integrable_closedWeightedGradientDensity (u : sobolevGraphClosure n) (s : Spins n) :
    Integrable (fun x => (∑ i : Fin n, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) *
      ‖u.val (s, none) x‖ ^ 2) := by
  simp only [Finset.sum_mul]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (closedWeightedGradientEntry_integral f hf hD u s i j).1

theorem closedWeightedGradientEnergy_eq_integral (u : sobolevGraphClosure n) :
    closedWeightedGradientEnergy f hf hD u = ∑ s : Spins n,
      ∫ x, (∑ i : Fin n, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) *
        ‖u.val (s, none) x‖ ^ 2 := by
  unfold closedWeightedGradientEnergy
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    (closedWeightedGradientEntry_integral f hf hD u s i j).1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (closedWeightedGradientEntry_integral f hf hD u s i j).1)]
  exact Finset.sum_congr rfl fun j _ => (closedWeightedGradientEntry_integral f hf hD u s i j).2

theorem closedWeightedGradientEnergy_core (ψ : FermionFormCore n) :
    closedWeightedGradientEnergy f hf hD (formCoreToClosure n ψ) = weightedCoreAgmonError f ψ.val := by
  rw [closedWeightedGradientEnergy_eq_integral, weightedCoreAgmonError_eq_integral hf ψ.property.2]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [formCoreGraph_massEntry ψ s] with x hx
  change _ * ‖formCoreGraph n ψ (s, none) x‖ ^ 2 = _
  rw [hx]

end WeightedGradient

section Agmon

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
  (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

private theorem scalarMultiplierCore_twice (ψ : FermionFormCore n) :
    (scalarMultiplierCore f hf hperm (scalarMultiplierCore f hf hperm ψ)).val =
      localizeSpinor (fun x => f x ^ 2) ψ.val := by
  funext s x
  change f x • (f x • ψ.val s x) = (f x ^ 2) • ψ.val s x
  rw [pow_two, mul_smul]

theorem closedMass_scalarMultiplier_eq_massPair_square (u : sobolevGraphClosure n) :
    let F := scalarMultiplier f hf hB hD hperm
    closedMass (F u) = (closedMassPair n (F (F u)) u).re := by
  let F := scalarMultiplier f hf hB hD hperm
  change closedMass (F u) = (closedMassPair n (F (F u)) u).re
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => closedMass (F v) = (closedMassPair n (F (F v)) v).re) u ?_ ?_
  · exact isClosed_eq ((continuous_closedMass n).comp F.continuous)
      (Complex.continuous_re.comp (((closedMassPair n).continuous.comp
        (F.continuous.comp F.continuous)).clm_apply continuous_id))
  · intro ψ
    have hF (φ : FermionFormCore n) : F (formCoreToClosure n φ) =
        formCoreToClosure n (scalarMultiplierCore f hf hperm φ) := scalarMultiplier_core f hf hB hD hperm φ
    simp only [hF, closedMass]
    exact congrArg Complex.re (closedMassPair_core_agmon ψ (scalarMultiplierCore f hf hperm ψ)
      (scalarMultiplierCore f hf hperm (scalarMultiplierCore f hf hperm ψ)) rfl
      (scalarMultiplierCore_twice f hf hperm ψ))

/-- Exact weighted-energy identity on the completed Coulomb form domain. -/
theorem closedShiftedElectronicPair_agmon (m : Molecule) (Y : Configuration m) (C : ℝ)
    (u : sobolevGraphClosure n) :
    let Q := closedShiftedElectronicPair m Y n C
    let F := scalarMultiplier f hf hB hD hperm
    (Q (F u) (F u)).re - (Q (F (F u)) u).re = closedWeightedGradientEnergy f hf hD u := by
  let Q := closedShiftedElectronicPair m Y n C
  let F := scalarMultiplier f hf hB hD hperm
  change (Q (F u) (F u)).re - (Q (F (F u)) u).re = closedWeightedGradientEnergy f hf hD u
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => (Q (F v) (F v)).re - (Q (F (F v)) v).re = closedWeightedGradientEnergy f hf hD v)
    u ?_ ?_
  · exact isClosed_eq
      ((Complex.continuous_re.comp ((Q.continuous.comp F.continuous).clm_apply F.continuous)).sub
        (Complex.continuous_re.comp ((Q.continuous.comp (F.continuous.comp F.continuous)).clm_apply continuous_id)))
      (continuous_closedWeightedGradientEnergy f hf hD)
  · intro ψ
    have hF (φ : FermionFormCore n) : F (formCoreToClosure n φ) =
        formCoreToClosure n (scalarMultiplierCore f hf hperm φ) := scalarMultiplier_core f hf hB hD hperm φ
    simp only [hF, closedWeightedGradientEnergy_core, Q]
    exact closedShiftedElectronicPair_core_agmon m Y C ψ (scalarMultiplierCore f hf hperm ψ)
      (scalarMultiplierCore f hf hperm (scalarMultiplierCore f hf hperm ψ)) hf rfl
      (scalarMultiplierCore_twice f hf hperm ψ)

end Agmon

/-- A ground-state multiplier has an exact excess energy given by its weighted derivative density. -/
theorem closedFragmentEnergyForm_scalarMultiplier_agmon (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x) :
    let v := scalarMultiplier f hf hB hD hperm u
    closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v =
      ∑ s : Spins n, ∫ x,
        (∑ i : Fin n, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) *
          ‖u.val (s, none) x‖ ^ 2 := by
  let C := coulombFormShift m n
  let Q := closedShiftedElectronicPair m Y n C
  let F := scalarMultiplier f hf hB hD hperm
  have hMass : closedMass (F u) = (closedMassPair n (F (F u)) u).re :=
    closedMass_scalarMultiplier_eq_massPair_square f hf hB hD hperm u
  have hI : (Q (F u) (F u)).re - (Q (F (F u)) u).re = closedWeightedGradientEnergy f hf hD u :=
    closedShiftedElectronicPair_agmon f hf hB hD hperm m Y C u
  have hEigen := closedFragmentMinimizer_weakEigen m Y n u hu.1 hu.2 (F (F u))
  change Q (F (F u)) u = _ at hEigen
  have hRe := congrArg Complex.re hEigen
  rw [← closedMassPair_eq_physical] at hRe
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hMass] at hRe
  change closedFragmentEnergyForm m Y n (F u) - _ = _
  rw [closedFragmentEnergyForm_eq_shifted m Y n C, ← closedWeightedGradientEnergy_eq_integral f hf hD u]
  unfold nuclearEnergyShift at hRe
  change (Q (F (F u)) u).re =
    (fragmentGroundEnergy m Y n - (nuclearRepulsion m Y - (C + 1))) * closedMass (F u) at hRe
  linarith only [hI, hRe]

end Isomerization
