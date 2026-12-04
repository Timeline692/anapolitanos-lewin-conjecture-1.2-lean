import Isomerization.ClosedForm
import Isomerization.IMS

open MeasureTheory Filter ContinuousLinearMap
open scoped BigOperators ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The derivative contribution of a real multiplier in the Agmon identity. -/
def weightedCoreAgmonError (f : Positions n → ℝ) (ψ : Spinor n) : ℝ :=
  ∑ s, ∑ i, ∑ j, ∫ x, (fderiv ℝ f x (coordinateDirection i j)) ^ 2 * ‖ψ s x‖ ^ 2

private def coreDirectionalPair (φ ψ : FermionFormCore n) (s : Spins n) (i : Fin n) (j : Fin 3)
    (x : Positions n) : ℂ :=
  conj (fderiv ℝ (φ.val s) x (coordinateDirection i j)) *
    fderiv ℝ (ψ.val s) x (coordinateDirection i j)

/-- The mixed kinetic pairing of two smooth core spinors. -/
def coreMixedKinetic (φ ψ : FermionFormCore n) : ℂ :=
  ∑ s, ∑ i, ∑ j, ∫ x, coreDirectionalPair φ ψ s i j x

private theorem lpInner_eq_integral_of_ae (u v : SpinorL2 n) {f g : Positions n → ℂ}
    (hf : (u : Positions n → ℂ) =ᵐ[volume] f) (hg : (v : Positions n → ℂ) =ᵐ[volume] g) :
    inner ℂ u v = ∫ x, conj (f x) * g x := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]
  exact RCLike.inner_apply' (f x) (g x)

private theorem coreDirectionalPair_integrable (φ ψ : FermionFormCore n) (s : Spins n)
    (i : Fin n) (j : Fin 3) : Integrable (coreDirectionalPair φ ψ s i j) := by
  let u : SpinorL2 n := formCoreGraph n φ (s, some (i, j))
  let v : SpinorL2 n := formCoreGraph n ψ (s, some (i, j))
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u v).congr
  filter_upwards [formCoreGraph_derivativeEntry φ s i j, formCoreGraph_derivativeEntry ψ s i j] with x hx hy
  change inner ℂ (u x) (v x) = _
  change u x = _ at hx
  change v x = _ at hy
  rw [hx, hy]
  exact RCLike.inner_apply' _ _

private theorem closedMassPair_core_eq_integral (φ ψ : FermionFormCore n) :
    closedMassPair n (formCoreToClosure n φ) (formCoreToClosure n ψ) =
      ∑ s, ∫ x, conj (φ.val s x) * ψ.val s x := by
  rw [closedMassPair_apply]
  exact Finset.sum_congr rfl (fun s _ => lpInner_eq_integral_of_ae _ _
    (formCoreGraph_massEntry φ s) (formCoreGraph_massEntry ψ s))

private theorem inner_formCoreToClosure_eq_coreMixedKinetic (φ ψ : FermionFormCore n) :
    inner ℂ (formCoreToClosure n φ) (formCoreToClosure n ψ) =
      closedMassPair n (formCoreToClosure n φ) (formCoreToClosure n ψ) + coreMixedKinetic φ ψ := by
  change inner ℂ (formCoreGraph n φ) (formCoreGraph n ψ) = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type]
  rw [Finset.sum_add_distrib, closedMassPair_apply]
  congr 1
  exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
    (fun j _ => lpInner_eq_integral_of_ae _ _ (formCoreGraph_derivativeEntry φ s i j)
      (formCoreGraph_derivativeEntry ψ s i j))))

/-- The full shifted mixed form on smooth states, in terms of physical
mass, kinetic and potential pairings. -/
theorem closedShiftedElectronicPair_core_mixed_eq (m : Molecule) (Y : Configuration m) (C : ℝ)
    (φ ψ : FermionFormCore n) :
    closedShiftedElectronicPair m Y n C (formCoreToClosure n φ) (formCoreToClosure n ψ) =
      coreMixedKinetic φ ψ + ((C + 1 : ℝ) : ℂ) * closedMassPair n (formCoreToClosure n φ) (formCoreToClosure n ψ) +
        electronicPotentialPair m Y φ.val ψ.val := by
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, innerSL_apply, inner_formCoreToClosure_eq_coreMixedKinetic,
    closedElectronicPotentialPair_core, Complex.ofReal_add, Complex.ofReal_one]
  ring

private theorem multiplier_value_pair (f : ℝ) (z : ℂ) :
    conj (f • z) * (f • z) = conj ((f ^ 2) • z) * z := by
  simp only [Complex.real_smul, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- Moving one real multiplier across the mass pairing squares it exactly. -/
theorem closedMassPair_core_agmon (ψ φ ξ : FermionFormCore n) {f : Positions n → ℝ}
    (hφ : φ.val = localizeSpinor f ψ.val)
    (hξ : ξ.val = localizeSpinor (fun x => f x ^ 2) ψ.val) :
    closedMassPair n (formCoreToClosure n φ) (formCoreToClosure n φ) =
      closedMassPair n (formCoreToClosure n ξ) (formCoreToClosure n ψ) := by
  rw [closedMassPair_core_eq_integral, closedMassPair_core_eq_integral]
  simp_rw [hφ, hξ, localizeSpinor, multiplier_value_pair]

private theorem electronicPotentialPair_core_agmon (m : Molecule) (Y : Configuration m)
    (ψ φ ξ : FermionFormCore n) {f : Positions n → ℝ}
    (hφ : φ.val = localizeSpinor f ψ.val)
    (hξ : ξ.val = localizeSpinor (fun x => f x ^ 2) ψ.val) :
    electronicPotentialPair m Y φ.val φ.val = electronicPotentialPair m Y ξ.val ψ.val := by
  simp only [electronicPotentialPair, electronicPotentialPairDensity, hφ, hξ, localizeSpinor,
    mul_assoc, multiplier_value_pair]

private theorem localizeSpinor_fderiv_apply {f : Positions n → ℝ} {ψ : Spinor n}
    (hf : Differentiable ℝ f) (s : Spins n) (hψ : Differentiable ℝ (ψ s)) (x v : Positions n) :
    fderiv ℝ (localizeSpinor f ψ s) x v = f x • fderiv ℝ (ψ s) x v + fderiv ℝ f x v • ψ s x := by
  have hd := ((hf x).hasFDerivAt.fun_smul (hψ x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y • ψ s y) x v = _
  rw [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]

private theorem fderiv_sq_apply {f : Positions n → ℝ} (hf : Differentiable ℝ f) (x v : Positions n) :
    fderiv ℝ (fun y => f y ^ 2) x v = 2 * f x * fderiv ℝ f x v := by
  have h := congrArg (fun D : Positions n →L[ℝ] ℝ => D v) ((hf x).hasFDerivAt.pow 2).fderiv
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul, two_nsmul,
    show (2 : ℕ) - 1 = 1 by decide, pow_one, two_mul] using h

private theorem directional_agmon_algebra (a b : ℝ) (z d : ℂ) :
    (conj (a • d + b • z) * (a • d + b • z)).re -
      (conj (a ^ 2 • d + (2 * a * b) • z) * d).re = b ^ 2 * ‖z‖ ^ 2 := by
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem coreDirectionalPair_agmon (ψ φ ξ : FermionFormCore n) {f : Positions n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : φ.val = localizeSpinor f ψ.val)
    (hξ : ξ.val = localizeSpinor (fun x => f x ^ 2) ψ.val)
    (s : Spins n) (i : Fin n) (j : Fin 3) (x : Positions n) :
    (coreDirectionalPair φ φ s i j x).re - (coreDirectionalPair ξ ψ s i j x).re =
      (fderiv ℝ f x (coordinateDirection i j)) ^ 2 * ‖ψ.val s x‖ ^ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hd2 : Differentiable ℝ (fun x => f x ^ 2) := hd.pow 2
  have hψ : Differentiable ℝ (ψ.val s) := (ψ.property.2 s).1.differentiable (by simp)
  rw [coreDirectionalPair, coreDirectionalPair, hφ, hξ,
    localizeSpinor_fderiv_apply hd s hψ, localizeSpinor_fderiv_apply hd2 s hψ, fderiv_sq_apply hd]
  exact directional_agmon_algebra _ _ _ _

private theorem coreMixedKinetic_agmon (ψ φ ξ : FermionFormCore n) {f : Positions n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hφ : φ.val = localizeSpinor f ψ.val)
    (hξ : ξ.val = localizeSpinor (fun x => f x ^ 2) ψ.val) :
    (coreMixedKinetic φ φ).re - (coreMixedKinetic ξ ψ).re = weightedCoreAgmonError f ψ.val := by
  calc
    _ = ∑ s, ∑ i, ∑ j, (((∫ x, coreDirectionalPair φ φ s i j x) : ℂ).re -
        ((∫ x, coreDirectionalPair ξ ψ s i j x) : ℂ).re) := by
      simp only [coreMixedKinetic, Complex.re_sum, Finset.sum_sub_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
      have h₁ := coreDirectionalPair_integrable φ φ s i j
      have h₂ := coreDirectionalPair_integrable ξ ψ s i j
      have hr₁ : (∫ x, (coreDirectionalPair φ φ s i j x).re) = (∫ x, coreDirectionalPair φ φ s i j x).re :=
        integral_re h₁
      have hr₂ : (∫ x, (coreDirectionalPair ξ ψ s i j x).re) = (∫ x, coreDirectionalPair ξ ψ s i j x).re :=
        integral_re h₂
      have hint₁ : Integrable (fun x => (coreDirectionalPair φ φ s i j x).re) := Complex.reCLM.integrable_comp h₁
      have hint₂ : Integrable (fun x => (coreDirectionalPair ξ ψ s i j x).re) := Complex.reCLM.integrable_comp h₂
      rw [← hr₁, ← hr₂, ← integral_sub hint₁ hint₂]
      exact integral_congr_ae (Eventually.of_forall (coreDirectionalPair_agmon ψ φ ξ hf hφ hξ s i j))

set_option maxHeartbeats 700000 in
/-- Agmon's multiplier identity on the smooth fermionic core. The mass and
Coulomb terms cancel exactly, and the kinetic remainder is the multiplier gradient. -/
theorem closedShiftedElectronicPair_core_agmon (m : Molecule) (Y : Configuration m) (C : ℝ)
    (ψ φ ξ : FermionFormCore n) {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : φ.val = localizeSpinor f ψ.val) (hξ : ξ.val = localizeSpinor (fun x => f x ^ 2) ψ.val) :
    (closedShiftedElectronicPair m Y n C (formCoreToClosure n φ) (formCoreToClosure n φ)).re -
      (closedShiftedElectronicPair m Y n C (formCoreToClosure n ξ) (formCoreToClosure n ψ)).re =
        weightedCoreAgmonError f ψ.val := by
  calc
    _ = (coreMixedKinetic φ φ).re - (coreMixedKinetic ξ ψ).re := by
      let M := ((C + 1 : ℝ) : ℂ) * closedMassPair n (formCoreToClosure n φ) (formCoreToClosure n φ)
      let V := electronicPotentialPair m Y φ.val φ.val
      have h₁ : closedShiftedElectronicPair m Y n C (formCoreToClosure n φ) (formCoreToClosure n φ) =
          coreMixedKinetic φ φ + M + V := closedShiftedElectronicPair_core_mixed_eq m Y C φ φ
      have h₂ : closedShiftedElectronicPair m Y n C (formCoreToClosure n ξ) (formCoreToClosure n ψ) =
          coreMixedKinetic ξ ψ + M + V := by
        exact (closedShiftedElectronicPair_core_mixed_eq m Y C ξ ψ).trans
          (congrArg₂ (fun a b : ℂ => coreMixedKinetic ξ ψ + ((C + 1 : ℝ) : ℂ) * a + b)
            (closedMassPair_core_agmon ψ φ ξ hφ hξ).symm (electronicPotentialPair_core_agmon m Y ψ φ ξ hφ hξ).symm)
      rw [h₁, h₂]
      simp only [Complex.add_re]
      ring
    _ = _ := coreMixedKinetic_agmon ψ φ ξ hf hφ hξ

theorem weightedCoreAgmonError_nonneg (f : Positions n → ℝ) (ψ : Spinor n) :
    0 ≤ weightedCoreAgmonError f ψ := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))))

theorem weightedCoreAgmonError_integrable_term {f : Positions n → ℝ} {ψ : Spinor n}
    (hf : ContDiff ℝ ∞ f) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    Integrable (fun x => (fderiv ℝ f x (coordinateDirection i j)) ^ 2 * ‖ψ s x‖ ^ 2) := by
  have hcont : Continuous (fun x => (fderiv ℝ f x (coordinateDirection i j)) ^ 2) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hc : HasCompactSupport (fun x => ‖ψ s x‖ ^ 2) := (hψ s).2.norm.mono (by simp)
  exact (hcont.mul ((hψ s).1.continuous.norm.pow 2)).integrable_of_hasCompactSupport hc.mul_left

/-- The error can be written by integrating the pointwise gradient square sum. -/
theorem weightedCoreAgmonError_eq_integral {f : Positions n → ℝ} {ψ : Spinor n}
    (hf : ContDiff ℝ ∞ f) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    weightedCoreAgmonError f ψ = ∑ s, ∫ x,
      (∑ i, ∑ j, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) * ‖ψ s x‖ ^ 2 := by
  unfold weightedCoreAgmonError
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => weightedCoreAgmonError_integrable_term hf hψ s i j))]
  exact Finset.sum_congr rfl (fun i _ =>
    (integral_finset_sum _ (fun j _ => weightedCoreAgmonError_integrable_term hf hψ s i j)).symm)

end Isomerization
