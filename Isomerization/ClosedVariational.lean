import Isomerization.ClosedForm
import Isomerization.FormEmbedding

open Set Filter
open scoped BigOperators InnerProductSpace Topology

namespace Isomerization

noncomputable section

/-- The physical squared L² norm of a vector in the completed form domain. -/
def closedMass {n : ℕ} (u : sobolevGraphClosure n) : ℝ :=
  (closedMassPair n u u).re

theorem continuous_closedMass (n : ℕ) :
    Continuous (closedMass : sobolevGraphClosure n → ℝ) :=
  Complex.continuous_re.comp ((closedMassPair n).continuous.clm_apply continuous_id)

theorem closedMass_core {n : ℕ} (ψ : FermionFormCore n) :
    closedMass (formCoreToClosure n ψ) = mass ψ.val :=
  closedMassPair_core_self ψ

theorem closedMass_eq_norm_sq_formEmbedding {n : ℕ} (u : sobolevGraphClosure n) :
    closedMass u = ‖formEmbedding n u‖ ^ 2 := by
  rw [closedMass, closedMassPair_apply, Complex.re_sum]
  change (∑ s : Spins n, (⟪u.val (s, none), u.val (s, none)⟫_ℂ).re) =
    ‖(formEmbedding n u).val‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => inner_self_eq_norm_sq (𝕜 := ℂ) (u.val (s, none))

theorem closedMass_smul_real {n : ℕ} (r : ℝ) (u : sobolevGraphClosure n) :
    closedMass ((r : ℂ) • u) = r ^ 2 * closedMass u := by
  let P := closedMassPair n
  change (P ((r : ℂ) • u) ((r : ℂ) • u)).re = r ^ 2 * (P u u).re
  rw [map_smul, ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply]
  have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [hr, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private def normalizeClosed {n : ℕ} (u : sobolevGraphClosure n) : sobolevGraphClosure n :=
  ((Real.sqrt (closedMass u))⁻¹ : ℝ) • u

private theorem normalizeClosed_eq {n : ℕ} {u : sobolevGraphClosure n}
    (hu : closedMass u = 1) : normalizeClosed u = u := by
  simp [normalizeClosed, hu]

private theorem normalizeClosed_mass {n : ℕ} {u : sobolevGraphClosure n}
    (hu : 0 < closedMass u) : closedMass (normalizeClosed u) = 1 := by
  change closedMass ((((Real.sqrt (closedMass u))⁻¹ : ℝ) : ℂ) • u) = 1
  rw [closedMass_smul_real]
  calc
    _ = ((Real.sqrt (closedMass u))⁻¹ * Real.sqrt (closedMass u)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu.le]
    _ = 1 := by rw [inv_mul_cancel₀ (Real.sqrt_pos.2 hu).ne', one_pow]

private theorem continuousAt_normalizeClosed {n : ℕ} {u : sobolevGraphClosure n}
    (hu : 0 < closedMass u) : ContinuousAt normalizeClosed u := by
  have hc : Continuous (fun x : sobolevGraphClosure n => Real.sqrt (closedMass x)) :=
    Real.continuous_sqrt.comp (continuous_closedMass n)
  exact (hc.continuousAt.inv₀ (Real.sqrt_pos.2 hu).ne').smul continuousAt_id

/-- The mass-one smooth core is dense in the mass-one completed form domain. -/
theorem mem_closure_normalizedGraphCore {n : ℕ} {u : sobolevGraphClosure n}
    (hu : closedMass u = 1) :
    u ∈ closure (formCoreToClosure n '' {ψ | mass ψ.val = 1}) := by
  let posPart : Set (sobolevGraphClosure n) := {x | 0 < closedMass x}
  have hp : u ∈ posPart := by simp [posPart, hu]
  have hpo : IsOpen posPart := isOpen_lt continuous_const (continuous_closedMass n)
  have hd := (formCoreToClosure_denseRange n) u
  have hclose : u ∈ closure (range (formCoreToClosure n) ∩ posPart) :=
    ((mem_closure_iff_frequently.mp hd).and_eventually (hpo.mem_nhds hp)).mem_closure
  have hnormalized := mem_closure_image (continuousAt_normalizeClosed hp) hclose
  rw [normalizeClosed_eq hu] at hnormalized
  apply closure_mono _ hnormalized
  rintro _ ⟨_, ⟨⟨ψ, rfl⟩, hψ⟩, rfl⟩
  let ψ' : FermionFormCore n := (Real.sqrt (closedMass (formCoreToClosure n ψ)))⁻¹ • ψ
  have hmap : formCoreToClosure n ψ' = normalizeClosed (formCoreToClosure n ψ) := by
    change formCoreToClosure n ((((Real.sqrt (closedMass (formCoreToClosure n ψ)))⁻¹ : ℝ) : ℂ) • ψ) =
      normalizeClosed (formCoreToClosure n ψ)
    rw [map_smul]
    rfl
  refine ⟨ψ', ?_, hmap⟩
  change mass ψ'.val = 1
  rw [← closedMass_core ψ', hmap, normalizeClosed_mass hψ]

/-- The physical energy on mass-one vectors of the completed form domain. -/
def closedFragmentTrialEnergy (m : Molecule) (Y : Configuration m) (k : ℕ) (C : ℝ)
    (u : sobolevGraphClosure k) : ℝ :=
  (closedShiftedElectronicPair m Y k C u u).re + nuclearRepulsion m Y - (C + 1)

theorem continuous_closedFragmentTrialEnergy (m : Molecule) (Y : Configuration m)
    (k : ℕ) (C : ℝ) : Continuous (closedFragmentTrialEnergy m Y k C) := by
  have hdiag := Complex.continuous_re.comp
    ((closedShiftedElectronicPair m Y k C).continuous.clm_apply continuous_id)
  exact (hdiag.add continuous_const).sub continuous_const

theorem closedFragmentTrialEnergy_core (m : Molecule) (Y : Configuration m) {k : ℕ} (C : ℝ)
    (ψ : FermionFormCore k) (hψ : mass ψ.val = 1) :
    closedFragmentTrialEnergy m Y k C (formCoreToClosure k ψ) = fragmentEnergyForm m Y k ψ.val := by
  unfold closedFragmentTrialEnergy
  rw [closedShiftedElectronicPair_core_self]
  unfold shiftedElectronicForm fragmentEnergyForm
  rw [hψ]
  ring

/-- Completing the operator form domain leaves the normalized variational
ground energy unchanged. -/
theorem closedFragmentTrialEnergy_sInf (m : Molecule) (Y : Configuration m) (k : ℕ) (C : ℝ) :
    sInf (closedFragmentTrialEnergy m Y k C '' {u | closedMass u = 1}) =
      fragmentGroundEnergy m Y k := by
  let A := fragmentEnergyForm m Y k '' {ψ | testState ψ}
  let B := closedFragmentTrialEnergy m Y k C '' {u | closedMass u = 1}
  change sInf B = sInf A
  have hAB : A ⊆ B := by
    rintro _ ⟨ψ, hψ, rfl⟩
    let φ : FermionFormCore k := ⟨ψ, hψ.1, hψ.2.1⟩
    refine ⟨formCoreToClosure k φ, ?_, ?_⟩
    · exact (closedMass_core φ).trans hψ.2.2
    · exact closedFragmentTrialEnergy_core m Y C φ hψ.2.2
  have hLB : ∀ x ∈ B, sInf A ≤ x := by
    rintro _ ⟨u, hu, rfl⟩
    have hc : IsClosed {u | sInf A ≤ closedFragmentTrialEnergy m Y k C u} :=
      isClosed_le continuous_const (continuous_closedFragmentTrialEnergy m Y k C)
    refine closure_minimal ?_ hc (mem_closure_normalizedGraphCore hu)
    rintro _ ⟨ψ, hψ, rfl⟩
    change fragmentGroundEnergy m Y k ≤ closedFragmentTrialEnergy m Y k C (formCoreToClosure k ψ)
    rw [closedFragmentTrialEnergy_core m Y C ψ hψ]
    exact fragmentGroundEnergy_le_trial m Y ⟨ψ.property.1, ψ.property.2, hψ⟩
  have hA : A.Nonempty := fragmentTrialEnergies_nonempty m Y k
  exact le_antisymm
    (le_csInf hA fun _ h => csInf_le ⟨sInf A, hLB⟩ (hAB h))
    (le_csInf (hA.mono hAB) hLB)

theorem closedFragmentTrialEnergy_sInf_physical (m : Molecule) (Y : Configuration m)
    (k : ℕ) (C : ℝ) :
    sInf (closedFragmentTrialEnergy m Y k C '' {u | ‖formEmbedding k u‖ = 1}) =
      fragmentGroundEnergy m Y k := by
  have h : {u | ‖formEmbedding k u‖ = 1} = {u | closedMass u = 1} := by
    ext u
    change ‖formEmbedding k u‖ = 1 ↔ closedMass u = 1
    rw [closedMass_eq_norm_sq_formEmbedding]
    constructor
    · intro hu
      rw [hu, one_pow]
    · intro hu
      have hr := congrArg Real.sqrt hu
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hr
  rw [h, closedFragmentTrialEnergy_sInf]

abbrev closedNeutralTrialEnergy (m : Molecule) (Y : Configuration m) (C : ℝ) :=
  closedFragmentTrialEnergy m Y m.electrons C

theorem continuous_closedNeutralTrialEnergy (m : Molecule) (Y : Configuration m) (C : ℝ) :
    Continuous (closedNeutralTrialEnergy m Y C) :=
  continuous_closedFragmentTrialEnergy m Y m.electrons C

theorem closedNeutralTrialEnergy_core (m : Molecule) (Y : Configuration m) (C : ℝ)
    (ψ : FermionFormCore m.electrons) (hψ : mass ψ.val = 1) :
    closedNeutralTrialEnergy m Y C (formCoreToClosure m.electrons ψ) = energyForm m Y ψ.val :=
  (closedFragmentTrialEnergy_core m Y C ψ hψ).trans
    (fragmentEnergyForm_neutral m Y ⟨ψ.property.1, ψ.property.2, hψ⟩)

theorem closedNeutralTrialEnergy_sInf (m : Molecule) (Y : Configuration m) (C : ℝ) :
    sInf (closedNeutralTrialEnergy m Y C '' {u | closedMass u = 1}) = groundEnergy m Y :=
  (closedFragmentTrialEnergy_sInf m Y m.electrons C).trans (fragmentGroundEnergy_neutral m Y)

theorem closedNeutralTrialEnergy_sInf_physical (m : Molecule) (Y : Configuration m) (C : ℝ) :
    sInf (closedNeutralTrialEnergy m Y C '' {u | ‖formEmbedding m.electrons u‖ = 1}) =
      groundEnergy m Y :=
  (closedFragmentTrialEnergy_sInf_physical m Y m.electrons C).trans
    (fragmentGroundEnergy_neutral m Y)

end

end Isomerization
