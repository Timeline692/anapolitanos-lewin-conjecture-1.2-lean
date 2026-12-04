import Isomerization.ClosedExteriorGap
import Isomerization.ClosedScalarMultiplier
import Isomerization.GroundSpectralGap
import Isomerization.WeightedCoreEnergy

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem weightedCoreAgmonError_le_of_derivative_bound (f : Positions n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (ψ : FermionFormCore n) {A b : ℝ}
    (h : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ A + b * f x ^ 2) :
    weightedCoreAgmonError f ψ.val ≤ A * mass ψ.val + b * mass (scalarMultiplierCore f hf hperm ψ).val := by
  rw [weightedCoreAgmonError_eq_integral hf ψ.property.2, mass, mass,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  let φ := scalarMultiplierCore f hf hperm ψ
  have hmass (x : Positions n) : ‖φ.val s x‖ ^ 2 = f x ^ 2 * ‖ψ.val s x‖ ^ 2 := by
    change ‖f x • ψ.val s x‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hψi := (continuous_compact_mass_integrable (ψ.property.2 s).1.continuous (ψ.property.2 s).2).const_mul A
  have hφi := (continuous_compact_mass_integrable (φ.property.2 s).1.continuous (φ.property.2 s).2).const_mul b
  change _ ≤ A * (∫ x, ‖ψ.val s x‖ ^ 2) + b * (∫ x, ‖φ.val s x‖ ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hψi hφi]
  refine integral_mono_of_nonneg ?_ (hψi.add hφi) ?_
  · exact ae_of_all _ fun x => mul_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · exact ae_of_all _ fun x => by
      change (∑ i, ∑ j, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) * ‖ψ.val s x‖ ^ 2 ≤
        A * ‖ψ.val s x‖ ^ 2 + b * ‖φ.val s x‖ ^ 2
      rw [hmass]
      calc
        _ ≤ (A + b * f x ^ 2) * ‖ψ.val s x‖ ^ 2 := mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)
        _ = _ := by ring

private theorem derivative_square_multiplier_le {f : Positions n → ℝ}
    (hf : ContDiff ℝ ∞ f) {B D : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (x : Positions n) (i : Fin n) (j : Fin 3) :
    ‖fderiv ℝ (fun y => f y ^ 2) x (coordinateDirection i j)‖ ≤ 2 * B * max D 0 := by
  have hd := hf.differentiable (by simp) x
  have he : fderiv ℝ (fun y => f y ^ 2) x (coordinateDirection i j) =
      2 * f x * fderiv ℝ f x (coordinateDirection i j) := by
    rw [show (fun y => f y ^ 2) = f * f from funext fun y => pow_two _, fderiv_mul hd hd]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hB0 : 0 ≤ B := (norm_nonneg (f x)).trans (hB x)
  rw [he, norm_mul, norm_mul, Real.norm_of_nonneg zero_le_two]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB x) zero_le_two)
    ((hD x i j).trans (le_max_left _ _)) (norm_nonneg _) (mul_nonneg zero_le_two hB0)

set_option maxHeartbeats 900000 in
/-- The multiplier estimate on the closed Coulomb form follows from the
core identity and graph-norm continuity. -/
theorem closedFragmentEnergyForm_scalarMultiplier_le (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x) {A b : ℝ}
    (h : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ A + b * f x ^ 2) :
    let v := scalarMultiplier f hf hB hD hperm u
    closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤
      A * closedMass u + b * closedMass v := by
  let C := coulombFormShift m n
  let Q := closedShiftedElectronicPair m Y n C
  let F := scalarMultiplier f hf hB hD hperm
  have hf₂ : ContDiff ℝ ∞ (fun x => f x ^ 2) := hf.pow 2
  have hB₂ (x : Positions n) : ‖f x ^ 2‖ ≤ B ^ 2 := by
    rw [norm_pow]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hB x))).mpr (hB x)
  have hperm₂ (p : Equiv.Perm (Fin n)) (x : Positions n) : f (x ∘ p) ^ 2 = f x ^ 2 := by rw [hperm]
  let G := scalarMultiplier (fun x => f x ^ 2) hf₂ hB₂ (derivative_square_multiplier_le hf hB hD) hperm₂
  have hF (ψ : FermionFormCore n) : F (formCoreToClosure n ψ) =
      formCoreToClosure n (scalarMultiplierCore f hf hperm ψ) := scalarMultiplier_core f hf hB hD hperm ψ
  have hG (ψ : FermionFormCore n) : G (formCoreToClosure n ψ) =
      formCoreToClosure n (scalarMultiplierCore (fun x => f x ^ 2) hf₂ hperm₂ ψ) :=
    scalarMultiplier_core (fun x => f x ^ 2) hf₂ hB₂ (derivative_square_multiplier_le hf hB hD) hperm₂ ψ
  have hMass (v : sobolevGraphClosure n) : closedMass (F v) = (closedMassPair n (G v) v).re := by
    refine (formCoreToClosure_denseRange n).induction_on
      (p := fun v => closedMass (F v) = (closedMassPair n (G v) v).re) v ?_ ?_
    · exact isClosed_eq ((continuous_closedMass n).comp F.continuous)
        (Complex.continuous_re.comp (((closedMassPair n).continuous.comp G.continuous).clm_apply continuous_id))
    · intro ψ
      rw [hF, hG, closedMass, closedMassPair_core_agmon ψ (scalarMultiplierCore f hf hperm ψ)
        (scalarMultiplierCore (fun x => f x ^ 2) hf₂ hperm₂ ψ) rfl rfl]
  have hI (v : sobolevGraphClosure n) :
      (Q (F v) (F v)).re - (Q (G v) v).re ≤ A * closedMass v + b * closedMass (F v) := by
    refine (formCoreToClosure_denseRange n).induction_on
      (p := fun v => (Q (F v) (F v)).re - (Q (G v) v).re ≤ A * closedMass v + b * closedMass (F v)) v ?_ ?_
    · exact isClosed_le
        ((Complex.continuous_re.comp ((Q.continuous.comp F.continuous).clm_apply F.continuous)).sub
          (Complex.continuous_re.comp ((Q.continuous.comp G.continuous).clm_apply continuous_id)))
        ((continuous_const.mul (continuous_closedMass n)).add
          (continuous_const.mul ((continuous_closedMass n).comp F.continuous)))
    · intro ψ
      rw [hF, hG, closedMass_core, closedMass_core,
        closedShiftedElectronicPair_core_agmon m Y C ψ (scalarMultiplierCore f hf hperm ψ)
          (scalarMultiplierCore (fun x => f x ^ 2) hf₂ hperm₂ ψ) hf rfl rfl]
      exact weightedCoreAgmonError_le_of_derivative_bound f hf hperm ψ h
  have hEigen := closedFragmentMinimizer_weakEigen m Y n u hu.1 hu.2 (G u)
  change Q (G u) u = _ at hEigen
  have hRe := congrArg Complex.re hEigen
  rw [← closedMassPair_eq_physical] at hRe
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hMass] at hRe
  change closedFragmentEnergyForm m Y n (F u) - _ ≤ _
  rw [closedFragmentEnergyForm_eq_shifted m Y n C]
  unfold nuclearEnergyShift at hRe
  change (Q (G u) u).re =
    (fragmentGroundEnergy m Y n - (nuclearRepulsion m Y - (C + 1))) * closedMass (F u) at hRe
  linarith only [hI u, hRe]

/-- A smooth multiplier supported in the exterior maps the entire form
domain into the graph-closed exterior Dirichlet domain. -/
theorem scalarMultiplier_mem_closedMultiClusterExteriorDomain {ι : Type*} [Fintype ι]
    (R : ℝ) (c : ι → Spatial) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ multiClusterExteriorRegion R c) (u : sobolevGraphClosure n) :
    scalarMultiplier f hf hB hD hperm u ∈ closedMultiClusterExteriorDomain R c := by
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => scalarMultiplier f hf hB hD hperm v ∈ closedMultiClusterExteriorDomain R c) u ?_ ?_
  · exact isClosed_closure.preimage (scalarMultiplier f hf hB hD hperm).continuous
  · intro ψ
    rw [scalarMultiplier_core]
    apply subset_closure
    refine ⟨_, fun s x hx => hsupp x (fun hz => hx ?_), rfl⟩
    change f x • ψ.val s x = 0
    rw [hz, zero_smul]

end Isomerization
