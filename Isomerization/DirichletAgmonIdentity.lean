import Isomerization.DirichletGroundState
import Isomerization.ClosedAgmonIdentity
import Isomerization.ClosedJetIntegrals

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- A smooth bounded symmetric scalar multiplier preserves every closed
Dirichlet form domain. -/
theorem scalarMultiplier_preserves_closedDirichletFormDomain (Ω : Set (Positions n))
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) :
    scalarMultiplier f hf hB hD hperm u ∈ closedDirichletFormDomain Ω := by
  let F := scalarMultiplier f hf hB hD hperm
  change u ∈ F ⁻¹' (closedDirichletFormDomain Ω : Set (sobolevGraphClosure n))
  change u ∈ (closedDirichletFormDomain Ω : Set (sobolevGraphClosure n)) at hu
  rw [closedDirichletFormDomain_carrier] at hu
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hu
  rintro _ ⟨ψ, hψ, rfl⟩
  change F (formCoreToClosure n ψ) ∈ (closedDirichletFormDomain Ω : Set (sobolevGraphClosure n))
  rw [closedDirichletFormDomain_carrier, scalarMultiplier_core f hf hB hD hperm]
  apply subset_closure
  refine ⟨_, fun s x hx => hψ s x (fun hzero => hx ?_), rfl⟩
  change f x • ψ.val s x = 0
  rw [hzero, smul_zero]

/-- The exact Agmon multiplier identity holds at the Dirichlet ground
energy for a normalized Dirichlet minimizer. -/
theorem closedDirichlet_groundMinimizer_scalarMultiplier_agmon
    (m : Molecule) (Y : Configuration m) {Ω : Set (Positions n)} {u : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain Ω) (hm : closedMass u = 1)
    (he : closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x) :
    let v := scalarMultiplier f hf hB hD hperm u
    closedFragmentEnergyForm m Y n v - closedDirichletGroundEnergy m Y Ω * closedMass v =
      ∑ s : Spins n, ∫ x,
        (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) * ‖u.val (s, none) x‖ ^ 2 := by
  let C := coulombFormShift m n
  let Q := closedShiftedElectronicPair m Y n C
  let F := scalarMultiplier f hf hB hD hperm
  have hMass : closedMass (F u) = (closedMassPair n (F (F u)) u).re :=
    closedMass_scalarMultiplier_eq_massPair_square f hf hB hD hperm u
  have hI : (Q (F u) (F u)).re - (Q (F (F u)) u).re = closedWeightedGradientEnergy f hf hD u :=
    closedShiftedElectronicPair_agmon f hf hB hD hperm m Y C u
  have hKeep {v : sobolevGraphClosure n} (hv : v ∈ closedDirichletFormDomain Ω) :
      F v ∈ closedDirichletFormDomain Ω :=
    scalarMultiplier_preserves_closedDirichletFormDomain Ω f hf hB hD hperm hv
  have hEigen := closedDirichlet_groundMinimizer_weakEigen m Y hu hm he (hKeep (hKeep hu))
  change Q (F (F u)) u = _ at hEigen
  have hRe := congrArg Complex.re hEigen
  rw [← closedMassPair_eq_physical] at hRe
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hMass] at hRe
  change closedFragmentEnergyForm m Y n (F u) - _ = _
  rw [closedFragmentEnergyForm_eq_shifted m Y n C, ← closedWeightedGradientEnergy_eq_integral f hf hD u]
  unfold nuclearEnergyShift at hRe
  change (Q (F (F u)) u).re =
    (closedDirichletGroundEnergy m Y Ω - (nuclearRepulsion m Y - (C + 1))) * closedMass (F u) at hRe
  linarith only [hI, hRe]

/-- A pointwise multiplier-gradient envelope gives the corresponding
closed-form Agmon estimate for a Dirichlet minimizer. -/
theorem closedDirichlet_groundMinimizer_scalarMultiplier_agmon_le
    (m : Molecule) (Y : Configuration m) {Ω : Set (Positions n)} {u : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain Ω) (hm : closedMass u = 1)
    (he : closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x) {A b : ℝ}
    (hgrad : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤
      A + b * f x ^ 2) :
    let v := scalarMultiplier f hf hB hD hperm u
    closedFragmentEnergyForm m Y n v - closedDirichletGroundEnergy m Y Ω * closedMass v ≤
      A * closedMass u + b * closedMass v := by
  intro v
  rw [closedDirichlet_groundMinimizer_scalarMultiplier_agmon m Y hu hm he f hf hB hD hperm,
    closedMass_eq_integral u, closedMass_eq_integral v, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  have hU := (spinorL2_integrable_norm_sq (u.val (s, none))).const_mul A
  have hV := (spinorL2_integrable_norm_sq (v.val (s, none))).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hU hV]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hU.add hV) ?_
  · exact mul_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · filter_upwards [scalarMultiplier_mass_ae f hf hB hD hperm u s] with x hx
    change (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) *
      ‖u.val (s, none) x‖ ^ 2 ≤ A * ‖u.val (s, none) x‖ ^ 2 + b * ‖v.val (s, none) x‖ ^ 2
    rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    calc
      _ ≤ (A + b * f x ^ 2) * ‖u.val (s, none) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hgrad x) (sq_nonneg _)
      _ = _ := by ring

end Isomerization
