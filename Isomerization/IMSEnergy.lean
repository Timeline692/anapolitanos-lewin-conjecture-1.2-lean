import Isomerization.IMS
import Isomerization.Sesquilinear

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The local error density for the three derivatives of one electron. -/
def localizationKineticErrorDensity (χ : ι → Positions n → ℝ) (ψ : Spinor n)
    (s : Spins n) (i : Fin n) (x : Positions n) : ℝ :=
  ∑ j : Fin 3, (∑ a, (fderiv ℝ (χ a) x (coordinateDirection i j)) ^ 2) * ‖ψ s x‖ ^ 2

/-- The total kinetic localization error, summed over electrons and spins. -/
def localizationKineticError (χ : ι → Positions n → ℝ) (ψ : Spinor n) : ℝ :=
  ∑ s, ∑ i, ∫ x, localizationKineticErrorDensity χ ψ s i x

theorem localizationKineticError_nonneg (χ : ι → Positions n → ℝ) (ψ : Spinor n) :
    0 ≤ localizationKineticError χ ψ := by
  unfold localizationKineticError localizationKineticErrorDensity
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem localizationKineticErrorDensity_integrable (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (ψ : Spinor n)
    (s : Spins n) (hψ : ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (i : Fin n) :
    Integrable (localizationKineticErrorDensity χ ψ s i) := by
  have hcont : Continuous (localizationKineticErrorDensity χ ψ s i) := by
    unfold localizationKineticErrorDensity
    apply continuous_finset_sum
    intro j _
    refine (continuous_finset_sum _ (fun a _ => ?_)).mul (hψ.1.continuous.norm.pow 2)
    exact (((hχ a).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hsupp : HasCompactSupport (fun x => ‖ψ s x‖ ^ 2) :=
    hψ.2.norm.mono fun _ => by simp
  refine hcont.integrable_of_hasCompactSupport (hsupp.mono ?_)
  intro x hx hz
  apply hx
  simp [localizationKineticErrorDensity, hz]

/-- A pointwise bound on the sum of squared cutoff derivatives controls the
integrated IMS error by the physical mass. -/
theorem localizationKineticError_le (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) {C : ℝ}
    (hC : ∀ x, ∑ i : Fin n, ∑ j : Fin 3,
      ∑ a, (fderiv ℝ (χ a) x (coordinateDirection i j)) ^ 2 ≤ C) :
    localizationKineticError χ ψ ≤ C * mass ψ := by
  unfold localizationKineticError mass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have herr (i : Fin n) := localizationKineticErrorDensity_integrable χ hχ ψ s (hψ s) i
  have hupper :=
    (continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).const_mul C
  rw [← integral_finset_sum _ (fun i _ => herr i), ← integral_const_mul]
  refine integral_mono (integrable_finset_sum Finset.univ (fun i _ => herr i)) hupper (fun x => ?_)
  change (∑ i, localizationKineticErrorDensity χ ψ s i x) ≤ C * ‖ψ s x‖ ^ 2
  calc
    _ = (∑ i : Fin n, ∑ j : Fin 3,
        ∑ a, (fderiv ℝ (χ a) x (coordinateDirection i j)) ^ 2) * ‖ψ s x‖ ^ 2 := by
      simp only [localizationKineticErrorDensity, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)

private theorem electronKineticDensity_integrable {f : Positions n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (i : Fin n) :
    Integrable (fun x => ∑ j : Fin 3, ‖fderiv ℝ f x (coordinateDirection i j)‖ ^ 2) := by
  apply integrable_finset_sum
  intro j _
  exact continuous_compact_mass_integrable
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (coordinateDirection i j))

private theorem localizeSpinor_electronKinetic_ims (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (s : Spins n) (i : Fin n) :
    (∑ a, electronKineticEnergy (localizeSpinor (χ a) ψ) s i) =
      electronKineticEnergy ψ s i + ∫ x, localizationKineticErrorDensity χ ψ s i x := by
  let base (x : Positions n) := ∑ j : Fin 3, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2
  let loc (a : ι) (x : Positions n) :=
    ∑ j : Fin 3, ‖fderiv ℝ (localizeSpinor (χ a) ψ s) x (coordinateDirection i j)‖ ^ 2
  have hpoint (x : Positions n) :
      (∑ a, loc a x) = base x + localizationKineticErrorDensity χ ψ s i x := by
    unfold loc base localizationKineticErrorDensity
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact localizeSpinor_directional_ims χ (fun a => (hχ a).differentiable (by simp)) hpart
      ψ s ((hψ s).1.differentiable (by simp)) x (coordinateDirection i j)
  have hbase : Integrable base := electronKineticDensity_integrable (hψ s).1 (hψ s).2 i
  have hloc (a : ι) : Integrable (loc a) := by
    obtain ⟨ha, hs⟩ := localizeSpinor_smooth (hχ a) hψ s
    exact electronKineticDensity_integrable ha hs i
  have herr := localizationKineticErrorDensity_integrable χ hχ ψ s (hψ s) i
  change (∑ a, ∫ x, loc a x) = (∫ x, base x) + _
  rw [← integral_finset_sum _ (fun a _ => hloc a), ← integral_add hbase herr]
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

/-- The integrated kinetic IMS identity for all electrons and spin components. -/
theorem localizeSpinor_kinetic_ims (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ a, kineticEnergy (localizeSpinor (χ a) ψ)) =
      kineticEnergy ψ + localizationKineticError χ ψ := by
  unfold kineticEnergy localizationKineticError
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => localizeSpinor_electronKinetic_ims χ hχ hpart ψ hψ s i

/-- Multiplication operators are preserved exactly by a quadratic partition of unity. -/
theorem localizeSpinor_weighted_mass (χ : ι → Positions n → ℝ)
    (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1) (ψ : Spinor n) (W : Positions n → ℝ)
    (hlocal : ∀ a s, Integrable (fun x => W x * ‖localizeSpinor (χ a) ψ s x‖ ^ 2)) :
    (∑ a, ∑ s, ∫ x, W x * ‖localizeSpinor (χ a) ψ s x‖ ^ 2) =
      ∑ s, ∫ x, W x * ‖ψ s x‖ ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← integral_finset_sum _ (fun a _ => hlocal a s)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (∑ a, W x * ‖localizeSpinor (χ a) ψ s x‖ ^ 2) = _
    rw [← Finset.mul_sum, localizeSpinor_norm_sq_sum χ hpart ψ s x]

theorem localizeSpinor_mass (χ : ι → Positions n → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ a, mass (localizeSpinor (χ a) ψ)) = mass ψ := by
  unfold mass
  have hl (a : ι) (s : Spins n) :
      Integrable (fun x => (1 : ℝ) * ‖localizeSpinor (χ a) ψ s x‖ ^ 2) := by
    obtain ⟨hs, hc⟩ := localizeSpinor_smooth (hχ a) hψ s
    simpa only [one_mul] using continuous_compact_mass_integrable hs.continuous hc
  simpa only [one_mul] using localizeSpinor_weighted_mass χ hpart ψ (fun _ => 1) hl

private theorem fragmentPotentialDensity_integrable (m : Molecule) (Y : Configuration m)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins n) :
    Integrable (fun x => fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) := by
  obtain ⟨_, _, h⟩ := electronic_potential_abs_integral_form_infinitesimal m n zero_lt_one
  have hm : Measurable (fun x => fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) :=
    (measurable_fragmentElectronicPotential m Y).mul ((hψ s).1.continuous.norm.pow 2).measurable
  refine (integrable_norm_iff hm.aestronglyMeasurable).1 (((h Y ψ hψ).1 s).congr ?_)
  exact Filter.Eventually.of_forall fun x => by
    change |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2 =
      ‖fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖ψ s x‖))]

theorem localizeSpinor_electronicPotential (m : Molecule) (Y : Configuration m)
    (χ : ι → Positions n → ℝ) (hχ : ∀ a, ContDiff ℝ ∞ (χ a))
    (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ a, (electronRepulsionEnergy (localizeSpinor (χ a) ψ) -
      fragmentElectronNuclearAttraction m Y n (localizeSpinor (χ a) ψ))) =
      electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y n ψ := by
  rw [← fragmentElectronicPotential_expectation m Y ψ hψ]
  have hloc (a : ι) := fragmentElectronicPotential_expectation m Y
    (localizeSpinor (χ a) ψ) (localizeSpinor_smooth (hχ a) hψ)
  simp_rw [← hloc]
  exact localizeSpinor_weighted_mass χ hpart ψ (fragmentElectronicPotential m Y)
    fun a s => fragmentPotentialDensity_integrable m Y _
      (localizeSpinor_smooth (hχ a) hψ) s

/-- The raw Coulomb form for an arbitrary occupation, with the scalar nuclear
repulsion weighted by the physical mass. -/
def unnormalizedFragmentEnergyForm (m : Molecule) (Y : Configuration m) (n : ℕ)
    (ψ : Spinor n) : ℝ :=
  kineticEnergy ψ + nuclearRepulsion m Y * mass ψ +
    (electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y n ψ)

theorem unnormalizedFragmentEnergyForm_of_testState (m : Molecule) (Y : Configuration m)
    {ψ : Spinor n} (hψ : testState ψ) :
    unnormalizedFragmentEnergyForm m Y n ψ = fragmentEnergyForm m Y n ψ := by
  unfold unnormalizedFragmentEnergyForm fragmentEnergyForm
  rw [hψ.2.2, mul_one]
  ring

/-- The full Coulomb IMS identity, including nuclear repulsion, on a
smooth compactly supported spinor of arbitrary electronic occupation. -/
theorem unnormalizedFragmentEnergyForm_ims (m : Molecule) (Y : Configuration m)
    (χ : ι → Positions n → ℝ) (hχ : ∀ a, ContDiff ℝ ∞ (χ a))
    (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ a, unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ a) ψ)) =
      unnormalizedFragmentEnergyForm m Y n ψ + localizationKineticError χ ψ := by
  unfold unnormalizedFragmentEnergyForm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    localizeSpinor_mass χ hχ hpart ψ hψ, localizeSpinor_kinetic_ims χ hχ hpart ψ hψ,
    localizeSpinor_electronicPotential m Y χ hχ hpart ψ hψ]
  ring

/-- The raw energy density in one spin component, with the scalar nuclear
term included as a multiplication operator. -/
def fragmentFormDensity (m : Molecule) (Y : Configuration m)
    (ψ : Spinor n) (s : Spins n) (x : Positions n) : ℝ :=
  (∑ i, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2) +
    (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) * ‖ψ s x‖ ^ 2

theorem fragmentFormDensity_integrable (m : Molecule) (Y : Configuration m)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (s : Spins n) : Integrable (fragmentFormDensity m Y ψ s) := by
  obtain ⟨hs, hc⟩ := hψ s
  unfold fragmentFormDensity
  simp only [add_mul, ← add_assoc]
  exact ((smooth_compact_kinetic_integrable hs hc).add
    ((continuous_compact_mass_integrable hs.continuous hc).const_mul _)).add
    (fragmentPotentialDensity_integrable m Y ψ hψ s)

theorem unnormalizedFragmentEnergyForm_eq_integral_density (m : Molecule)
    (Y : Configuration m) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    unnormalizedFragmentEnergyForm m Y n ψ = ∑ s, ∫ x, fragmentFormDensity m Y ψ s x := by
  have hspin (s : Spins n) :
      (∫ x, fragmentFormDensity m Y ψ s x) =
      (∑ i, electronKineticEnergy ψ s i) + nuclearRepulsion m Y * (∫ x, ‖ψ s x‖ ^ 2) +
        ∫ x, fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2 := by
    let T (x : Positions n) :=
      ∑ i, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2
    let N (x : Positions n) := nuclearRepulsion m Y * ‖ψ s x‖ ^ 2
    let V (x : Positions n) := fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2
    obtain ⟨hs, hc⟩ := hψ s
    have hT : Integrable T := smooth_compact_kinetic_integrable hs hc
    have hN : Integrable N :=
      (continuous_compact_mass_integrable hs.continuous hc).const_mul (nuclearRepulsion m Y)
    have hV : Integrable V := fragmentPotentialDensity_integrable m Y ψ hψ s
    have hT' : (∫ x, T x) = ∑ i, electronKineticEnergy ψ s i := by
      unfold T electronKineticEnergy
      exact integral_finset_sum _ (fun i _ => electronKineticDensity_integrable hs hc i)
    have hN' : (∫ x, N x) = nuclearRepulsion m Y * (∫ x, ‖ψ s x‖ ^ 2) :=
      integral_const_mul _ _
    calc
      _ = ∫ x, (T + N + V) x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change T x + (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) *
            ‖ψ s x‖ ^ 2 = T x + N x + V x
          unfold N V
          ring
      _ = (∫ x, (T + N) x) + ∫ x, V x := integral_add (hT.add hN) hV
      _ = (∫ x, T x) + (∫ x, N x) + ∫ x, V x :=
        congrArg (· + ∫ x, V x) (integral_add hT hN)
      _ = _ := by rw [hT', hN']
  unfold unnormalizedFragmentEnergyForm
  simp only [hspin, Finset.sum_add_distrib, ← Finset.mul_sum, kineticEnergy, mass,
    fragmentElectronicPotential_expectation m Y ψ hψ]

/-- The original Coulomb integral has this unnormalized decomposition for
every smooth compactly supported neutral-occupation spinor. -/
theorem energyForm_eq_unnormalizedFragmentEnergyForm (m : Molecule) (Y : Configuration m)
    (ψ : Spinor m.electrons)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    energyForm m Y ψ = unnormalizedFragmentEnergyForm m Y m.electrons ψ := by
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y ψ hψ]
  unfold energyForm
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  have hpotential :
      potential m Y x = nuclearRepulsion m Y + fragmentElectronicPotential m Y x := by
    change nuclearRepulsion m Y + repulsionSum (fun _ => 1) x -
        (∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)) =
      nuclearRepulsion m Y + (repulsionSum (fun _ => 1) x -
        (∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)))
    ring
  simp only [fragmentFormDensity, hpotential]

/-- The kinetic and Coulomb integrals in the original neutral form obey
the IMS identity on smooth compactly supported spinors. -/
theorem energyForm_ims (m : Molecule) (Y : Configuration m)
    (χ : ι → Positions m.electrons → ℝ) (hχ : ∀ a, ContDiff ℝ ∞ (χ a))
    (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1) (ψ : Spinor m.electrons)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ a, energyForm m Y (localizeSpinor (χ a) ψ)) =
      energyForm m Y ψ + localizationKineticError χ ψ := by
  have hloc (a : ι) := energyForm_eq_unnormalizedFragmentEnergyForm m Y
    (localizeSpinor (χ a) ψ) (localizeSpinor_smooth (hχ a) hψ)
  simp_rw [hloc, energyForm_eq_unnormalizedFragmentEnergyForm m Y ψ hψ]
  exact unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ hψ

end Isomerization
