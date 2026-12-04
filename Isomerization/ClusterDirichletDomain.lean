import Isomerization.ClosedExteriorGap
import Isomerization.ClosedScalarMultiplier
import Isomerization.VariationalEigenstate

open Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The subspace of smooth fermionic states vanishing outside a prescribed
set of electron configurations. -/
def fermionCoreSupportedIn (A : Set (Positions n)) : Submodule ℂ (FermionFormCore n) where
  carrier := {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}
  zero_mem' := by
    intro s x hx
    exact (hx rfl).elim
  add_mem' := by
    intro ψ φ hψ hφ s x hx
    by_contra! hA
    have hψ0 : ψ.val s x = 0 := by by_contra! h; exact hA (hψ s x h)
    have hφ0 : φ.val s x = 0 := by by_contra! h; exact hA (hφ s x h)
    apply hx
    change ψ.val s x + φ.val s x = _
    rw [hψ0, hφ0, add_zero]
  smul_mem' := by
    intro a ψ hψ s x hx
    apply hψ s x
    intro hz
    apply hx
    change a • ψ.val s x = _
    rw [hz, smul_zero]

/-- The Dirichlet form domain defined by completing the supported smooth
core in the physical graph norm. -/
def closedDirichletFormDomain (A : Set (Positions n)) : Submodule ℂ (sobolevGraphClosure n) :=
  ((fermionCoreSupportedIn A).map (formCoreToClosure n)).topologicalClosure

theorem closedDirichletFormDomain_carrier (A : Set (Positions n)) :
    (closedDirichletFormDomain A : Set (sobolevGraphClosure n)) =
      closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) := by
  rw [closedDirichletFormDomain, Submodule.topologicalClosure_coe, Submodule.map_coe]
  rfl

theorem scalarMultiplier_mem_closedDirichletFormDomain (A : Set (Positions n))
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ A) (u : sobolevGraphClosure n) :
    scalarMultiplier f hf hB hD hperm u ∈ closedDirichletFormDomain A := by
  change scalarMultiplier f hf hB hD hperm u ∈ (closedDirichletFormDomain A : Set (sobolevGraphClosure n))
  rw [closedDirichletFormDomain_carrier]
  refine (formCoreToClosure_denseRange n).induction_on
    (p := fun v => scalarMultiplier f hf hB hD hperm v ∈ _) u ?_ ?_
  · exact isClosed_closure.preimage (scalarMultiplier f hf hB hD hperm).continuous
  · intro ψ
    rw [scalarMultiplier_core]
    apply subset_closure
    refine ⟨_, fun s x hx => hsupp x (fun hz => hx ?_), rfl⟩
    change f x • ψ.val s x = 0
    rw [hz, zero_smul]

theorem closedFragmentEnergyForm_smul_real (m : Molecule) (Y : Configuration m)
    (r : ℝ) (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m Y n ((r : ℂ) • u) = r ^ 2 * closedFragmentEnergyForm m Y n u := by
  unfold closedFragmentEnergyForm
  simp only [map_smul, ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- The mass-one Rayleigh energies on a closed Dirichlet form subspace. -/
def dirichletTrialEnergies (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) : Set ℝ :=
  closedFragmentEnergyForm m Y n '' {u | u ∈ closedDirichletFormDomain A ∧ closedMass u = 1}

def closedDirichletGroundEnergy (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) : ℝ :=
  sInf (dirichletTrialEnergies m Y A)

theorem fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {E : ℝ} (hE : E ∈ dirichletTrialEnergies m Y A) :
    fragmentGroundEnergy m Y n ≤ E := by
  obtain ⟨u, ⟨_, hu⟩, rfl⟩ := hE
  have hn : ‖formEmbedding n u‖ = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding] at hu
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hu)
  rw [closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Y n (coulombFormShift m n) u hu]
  exact closedFragmentTrialEnergy_ge_ground_of_norm_one m Y n (coulombFormShift m n) u hn

theorem fragmentGroundEnergy_le_closedDirichletGroundEnergy (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hne : (dirichletTrialEnergies m Y A).Nonempty) :
    fragmentGroundEnergy m Y n ≤ closedDirichletGroundEnergy m Y A :=
  le_csInf hne (fun _ => fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y)

/-- Any nonzero Dirichlet state provides a normalized Rayleigh trial by
rescaling with its physical mass. -/
theorem div_energy_mem_dirichletTrialEnergies (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A)
    (hm : 0 < closedMass u) :
    closedFragmentEnergyForm m Y n u / closedMass u ∈ dirichletTrialEnergies m Y A := by
  let r := (Real.sqrt (closedMass u))⁻¹
  have hr : r ^ 2 = (closedMass u)⁻¹ := by dsimp only [r]; rw [inv_pow, Real.sq_sqrt hm.le]
  refine ⟨(r : ℂ) • u, ⟨(closedDirichletFormDomain A).smul_mem _ hu, ?_⟩, ?_⟩
  · rw [closedMass_smul_real, hr, inv_mul_cancel₀ hm.ne']
  · rw [closedFragmentEnergyForm_smul_real, hr, inv_mul_eq_div]

theorem fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh
    (m : Molecule) (Y : Configuration m) {A : Set (Positions n)}
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A) (hm : 0 < closedMass u) :
    fragmentGroundEnergy m Y n ≤ closedDirichletGroundEnergy m Y A ∧
      closedDirichletGroundEnergy m Y A ≤ closedFragmentEnergyForm m Y n u / closedMass u := by
  have h := div_energy_mem_dirichletTrialEnergies m Y hu hm
  exact ⟨fragmentGroundEnergy_le_closedDirichletGroundEnergy m Y ⟨_, h⟩,
    csInf_le ⟨_, fun _ => fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩ h⟩

end Isomerization
