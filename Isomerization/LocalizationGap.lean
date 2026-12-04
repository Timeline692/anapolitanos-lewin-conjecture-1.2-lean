import Isomerization.IMSEnergy
import Isomerization.ClosedVariational

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- A gap on every outside sector forces a low-energy state into the
distinguished sector and controls its Rayleigh quotient. -/
theorem localizationGap (inside : ι) (weight sectorEnergy : ι → ℝ)
    {E g ε : ℝ} (hweight : ∀ a, 0 ≤ weight a) (hsum : ∑ a, weight a = 1)
    (hinside : E * weight inside ≤ sectorEnergy inside)
    (houtside : ∀ a ≠ inside, (E + g) * weight a ≤ sectorEnergy a)
    (htotal : ∑ a, sectorEnergy a ≤ E + ε) (hε : 0 ≤ ε) (hsmall : ε < g / 2) :
    1 - ε / g ≤ weight inside ∧ 0 < weight inside ∧
      sectorEnergy inside / weight inside ≤ E + 2 * ε := by
  classical
  let others := (Finset.univ : Finset ι).erase inside
  have hw : (∑ a ∈ others, weight a) + weight inside = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ inside)).trans hsum
  have hq : (∑ a ∈ others, sectorEnergy a) + sectorEnergy inside ≤ E + ε :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ inside)).le.trans htotal
  have hw' : ∑ a ∈ others, weight a = 1 - weight inside := by linarith only [hw]
  have hgap : 0 < g := by linarith only [hε, hsmall]
  have hwle : weight inside ≤ 1 := by
    linarith only [hw, Finset.sum_nonneg (s := others) (fun a _ => hweight a)]
  have houtside' : (E + g) * (1 - weight inside) ≤ ∑ a ∈ others, sectorEnergy a := by
    rw [← hw', Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => houtside a (Finset.mem_erase.mp ha).1
  have hmass : 1 - ε / g ≤ weight inside := by
    have h : (1 - weight inside) * g ≤ ε := by
      nlinarith only [houtside', hinside, hq]
    linarith only [(le_div_iff₀ hgap).2 h]
  have hhalf : 1 / 2 < weight inside := by
    have hdiv : ε / g < 1 / 2 := (div_lt_iff₀ hgap).2 (by linarith only [hsmall])
    linarith only [hdiv, hmass]
  have hpos : 0 < weight inside := by linarith only [hhalf]
  refine ⟨hmass, hpos, (div_le_iff₀ hpos).2 ?_⟩
  have cout : 0 ≤ g * (1 - weight inside) :=
    mul_nonneg hgap.le (sub_nonneg.mpr hwle)
  have cerror : ε ≤ 2 * ε * weight inside := by
    nlinarith only [mul_nonneg hε (show 0 ≤ 2 * weight inside - 1 by linarith only [hhalf])]
  nlinarith only [houtside', hq, cout, cerror]

/-- The IMS reduction for a normalized fermionic fragment trial state.
The excess above the fragment energy and an upper bound on the kinetic
localization error enter as their sum. -/
theorem fragmentLocalizationGap (m : Molecule) (Y : Configuration m) {n : ℕ}
    (χ : ι → Positions n → ℝ) (inside : ι)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : testState ψ) {g ε η : ℝ}
    (htrial : fragmentEnergyForm m Y n ψ ≤ fragmentGroundEnergy m Y n + ε)
    (herr : localizationKineticError χ ψ ≤ η) (hsmall : ε + η < g / 2)
    (hinside : fragmentGroundEnergy m Y n * mass (localizeSpinor (χ inside) ψ) ≤
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ inside) ψ))
    (houtside : ∀ a ≠ inside, (fragmentGroundEnergy m Y n + g) * mass (localizeSpinor (χ a) ψ) ≤
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ a) ψ)) :
    1 - (ε + η) / g ≤ mass (localizeSpinor (χ inside) ψ) ∧
      0 < mass (localizeSpinor (χ inside) ψ) ∧
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ inside) ψ) /
          mass (localizeSpinor (χ inside) ψ) ≤ fragmentGroundEnergy m Y n + 2 * (ε + η) := by
  let weight (a : ι) := mass (localizeSpinor (χ a) ψ)
  let q (a : ι) := unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ a) ψ)
  have hw (a : ι) : 0 ≤ weight a :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hW : ∑ a, weight a = 1 :=
    (localizeSpinor_mass χ hχ hpart ψ hψ.2.1).trans hψ.2.2
  have hε : 0 ≤ ε := by linarith only [fragmentGroundEnergy_le_trial m Y hψ, htrial]
  have hη : 0 ≤ η := (localizationKineticError_nonneg χ ψ).trans herr
  have hQ : ∑ a, q a ≤ fragmentGroundEnergy m Y n + (ε + η) := by
    unfold q
    rw [unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ hψ.2.1,
      unnormalizedFragmentEnergyForm_of_testState m Y hψ]
    linarith only [htrial, herr]
  exact localizationGap inside weight q hw hW hinside houtside hQ (add_nonneg hε hη) hsmall

private theorem rawFragmentEnergy_core_diagonal (m : Molecule) (Y : Configuration m)
    {n : ℕ} (u : FermionFormCore n) :
    (closedShiftedElectronicPair m Y n (nuclearRepulsion m Y - 1)
      (formCoreToClosure n u) (formCoreToClosure n u)).re =
      unnormalizedFragmentEnergyForm m Y n u.val := by
  rw [closedShiftedElectronicPair_core_self]
  unfold shiftedElectronicForm unnormalizedFragmentEnergyForm
  ring

private theorem diagonal_real_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →SL[starRingEnd ℂ] V →L[ℂ] ℂ) (c : ℝ) (v : V) :
    (B ((c : ℂ) • v) ((c : ℂ) • v)).re = c ^ 2 * (B v v).re := by
  rw [(B ((c : ℂ) • v)).map_smul (c : ℂ) v, B.map_smulₛₗ (c : ℂ) v,
    ContinuousLinearMap.smul_apply]
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  simp only [hc, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem rawFragmentEnergy_core_real_smul (m : Molecule) (Y : Configuration m)
    {n : ℕ} (u : FermionFormCore n) (c : ℝ) :
    unnormalizedFragmentEnergyForm m Y n ((c : ℂ) • u).val =
      c ^ 2 * unnormalizedFragmentEnergyForm m Y n u.val := by
  rw [← rawFragmentEnergy_core_diagonal m Y ((c : ℂ) • u),
    ← rawFragmentEnergy_core_diagonal m Y u, (formCoreToClosure n).map_smul]
  exact diagonal_real_smul (closedShiftedElectronicPair m Y n (nuclearRepulsion m Y - 1)) c
    (formCoreToClosure n u)

/-- Normalizing a positive-mass fermionic core state preserves its zero
set and converts its raw form into its exact Rayleigh quotient. -/
theorem fragmentFormCore_exists_normalized (m : Molecule) (Y : Configuration m)
    {n : ℕ} (u : FermionFormCore n) (hu : 0 < mass u.val) :
    ∃ v : Spinor n, testState v ∧ (∀ s x, u.val s x = 0 → v s x = 0) ∧
      fragmentEnergyForm m Y n v = unnormalizedFragmentEnergyForm m Y n u.val / mass u.val := by
  let c := (Real.sqrt (mass u.val))⁻¹
  let v : FermionFormCore n := (c : ℂ) • u
  have hm : mass v.val = 1 := by
    change mass (fun s x => (c : ℂ) * u.val s x) = 1
    rw [mass_real_mul]
    simp only [c, inv_pow, Real.sq_sqrt hu.le, inv_mul_cancel₀ hu.ne']
  have hv : testState v.val := ⟨v.property.1, v.property.2, hm⟩
  refine ⟨v.val, hv, ?_, ?_⟩
  · intro s x hx
    change (c : ℂ) * u.val s x = 0
    rw [hx, mul_zero]
  · rw [← unnormalizedFragmentEnergyForm_of_testState m Y hv]
    change unnormalizedFragmentEnergyForm m Y n ((c : ℂ) • u).val = _
    rw [rawFragmentEnergy_core_real_smul, div_eq_mul_inv]
    simp only [c, inv_pow, Real.sq_sqrt hu.le, mul_comm]

/-- The ground-energy lower bound on an unnormalized fermionic core
state. The zero-mass case follows from injectivity into physical L². -/
theorem rawFragmentEnergy_ge_ground_mul_mass (m : Molecule) (Y : Configuration m)
    {n : ℕ} (u : FermionFormCore n) :
    fragmentGroundEnergy m Y n * mass u.val ≤ unnormalizedFragmentEnergyForm m Y n u.val := by
  have hmass : 0 ≤ mass u.val :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hmass with hm | hm
  · have hf : formEmbedding n (formCoreToClosure n u) = 0 := by
      apply norm_eq_zero.mp
      have hsq : ‖formEmbedding n (formCoreToClosure n u)‖ ^ 2 = 0 :=
        (closedMass_eq_norm_sq_formEmbedding _).symm.trans ((closedMass_core u).trans hm.symm)
      exact pow_eq_zero hsq
    have hzero : formCoreToClosure n u = 0 :=
      formEmbedding_injective n (hf.trans (map_zero (formEmbedding n)).symm)
    rw [← rawFragmentEnergy_core_diagonal m Y u, hzero, ← hm, mul_zero]
    simp
  · obtain ⟨v, hv, _, he⟩ := fragmentFormCore_exists_normalized m Y u hm
    exact (le_div_iff₀ hm).mp ((fragmentGroundEnergy_le_trial m Y hv).trans_eq he)

/-- If the inside localization preserves fermionic symmetry, it provides
a normalized trial state with the same support restriction. -/
theorem exists_normalized_inside_localization (m : Molecule) (Y : Configuration m) {n : ℕ}
    (χ : ι → Positions n → ℝ) (inside : ι)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1)
    (ψ : Spinor n) (hψ : testState ψ) {g ε η : ℝ}
    (htrial : fragmentEnergyForm m Y n ψ ≤ fragmentGroundEnergy m Y n + ε)
    (herr : localizationKineticError χ ψ ≤ η) (hsmall : ε + η < g / 2)
    (hanti : antisymmetric (localizeSpinor (χ inside) ψ))
    (houtside : ∀ a ≠ inside, (fragmentGroundEnergy m Y n + g) * mass (localizeSpinor (χ a) ψ) ≤
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ a) ψ)) :
    1 - (ε + η) / g ≤ mass (localizeSpinor (χ inside) ψ) ∧
      ∃ v : Spinor n, testState v ∧
        (∀ s x, localizeSpinor (χ inside) ψ s x = 0 → v s x = 0) ∧
        fragmentEnergyForm m Y n v ≤ fragmentGroundEnergy m Y n + 2 * (ε + η) := by
  let u : FermionFormCore n := ⟨localizeSpinor (χ inside) ψ, hanti,
    localizeSpinor_smooth (hχ inside) hψ.2.1⟩
  obtain ⟨hmass, hpos, henergy⟩ := fragmentLocalizationGap m Y χ inside hχ hpart ψ hψ
    htrial herr hsmall (rawFragmentEnergy_ge_ground_mul_mass m Y u) houtside
  obtain ⟨v, hv, hzero, he⟩ := fragmentFormCore_exists_normalized m Y u hpos
  exact ⟨hmass, v, hv, hzero, he.trans_le henergy⟩

end Isomerization
