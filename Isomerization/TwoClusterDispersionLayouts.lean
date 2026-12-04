import Isomerization.GroundMixedNeutralRayBinding

open scoped BigOperators

noncomputable section
namespace Isomerization

open private groundBasisMixture_axialWitness_congr rotateConfiguration_one_frame
  from Isomerization.GroundMixedNeutralRayBinding in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- Cancellation of the retained permanent moments in the physical
neutral bases gives strict binding for every sufficiently separated
translation of the prescribed shapes, with no direction restriction. -/
theorem exists_groundEnergy_lt_fragmentThreshold_on_dispersion_layouts
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ q : ElectronAllocation Bool m.electrons, q ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (q.val a))
    (p q : ℕ) (hOrder : 6 ≤ p + q) :
    (let f := nuclearFragment m ν false
     let b : FragmentBindingCondition f (Z false) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Z false) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Z false) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < p,
       ρ.axialMoment m ν false (Z false) (coulombGroundBasisFormOfBinding f (Z false) b) e j = 0) →
    (let f := nuclearFragment m ν true
     let b : FragmentBindingCondition f (Z true) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Z true) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Z true) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < q,
       ρ.axialMoment m ν true (Z true) (coulombGroundBasisFormOfBinding f (Z true) b) e j = 0) →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y : Configuration m) (c : Bool → Spatial),
      R ≤ dist (c true) (c false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Z a)) →
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Z m.electrons := by
  rintro ⟨ρ, hρ⟩ ⟨τ, hτ⟩
  obtain ⟨σ, hσ, h₁, h₂, δ, R, hδ, hR, hUpper⟩ :=
    exists_neutralMolecular_mixedProduct_dispersion_margin_rigid_uniform m ν Z hNuc₁ hNuc₂ hStrict
  obtain ⟨ρ', hρ', _⟩ := (groundBasisMixture_axialWitness_congr m ν false (Z false) h₁
    (fragmentBindingCondition_of_le_charge _ _ h₁.le) (fragmentBindingCondition_of_le_charge _ _ le_rfl)
    p False).mpr ⟨ρ, hρ, False.elim⟩
  obtain ⟨τ', hτ', _⟩ := (groundBasisMixture_axialWitness_congr m ν true (Z true) h₂
    (fragmentBindingCondition_of_le_charge _ _ h₂.le) (fragmentBindingCondition_of_le_charge _ _ le_rfl)
    q False).mpr ⟨τ, hτ, False.elim⟩
  refine ⟨R, hR, fun Y c hFar hY => ?_⟩
  let y := c true - c false
  let r := ‖y‖
  have hr : R ≤ r := by simpa only [r, y, dist_eq_norm] using hFar
  have hrPos : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  let e : {x : Spatial // ‖x‖ = 1} := ⟨r⁻¹ • y, by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrPos.le)]
    exact inv_mul_cancel₀ hrPos.ne'⟩
  have hSep : c true - c false = r • e.val := (smul_inv_smul₀ hrPos.ne' y).symm
  have hMargin := hUpper ρ' τ' p q hOrder hρ' hτ' 1 1 e Y c r hr hSep
    (by simpa only [rotateConfiguration_one_frame] using hY false)
    (by simpa only [rotateConfiguration_one_frame] using hY true)
  rw [fragmentThreshold_eq_neutral_referenceEnergy m ν Z σ hσ hStrict]
  by_contra! hNot
  have hNonneg := mul_nonneg (pow_nonneg hrPos.le 6) (sub_nonneg.mpr hNot)
  linarith only [hMargin, hNonneg, hδ]

end Isomerization
