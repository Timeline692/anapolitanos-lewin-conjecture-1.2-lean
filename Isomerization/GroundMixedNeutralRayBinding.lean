import Isomerization.GroundMixedNegativeDirection
import Isomerization.GroundMixedLeadingUniformUpper
import Isomerization.GroundMixedDispersionDominated

open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

private theorem groundBasisMixture_axialWitness_congr
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) {n n' : ℕ} (h : n = n')
    (hb : FragmentBindingCondition (nuclearFragment m ν side) Z n)
    (hb' : FragmentBindingCondition (nuclearFragment m ν side) Z n')
    (p : ℕ) (leading : Prop) :
    let f := nuclearFragment m ν side
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z n))
    let I' := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z n'))
    let U := coulombGroundBasisFormOfBinding f Z hb
    let U' := coulombGroundBasisFormOfBinding f Z hb'
    (∃ ρ : GroundCoefficientMixture I,
      (∀ e ∈ complexNullCone, ∀ j < p, ρ.axialMoment m ν side Z U e j = 0) ∧
      (leading → ∃ e ∈ complexNullCone, ρ.axialMoment m ν side Z U e p ≠ 0)) ↔
    (∃ ρ : GroundCoefficientMixture I',
      (∀ e ∈ complexNullCone, ∀ j < p, ρ.axialMoment m ν side Z U' e j = 0) ∧
      (leading → ∃ e ∈ complexNullCone, ρ.axialMoment m ν side Z U' e p ≠ 0)) := by
  subst n'
  rfl

private theorem rotateConfiguration_one_frame (m : Molecule) (Z : Configuration m) :
    rotateConfiguration m (SpatialSO3.toIsometry 1) Z = Z := by
  rw [SpatialSO3.toIsometry_one]
  apply Subtype.ext
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
/-- Every strictly preferred neutral partition into two nonempty fragments
binds at long range along a ray that keeps both labelled fragment shapes
and orientations fixed. Leading permanent terms allow a choice of direction;
if all retained permanent terms vanish, dispersion supplies the binding. -/
theorem exists_neutralMolecular_mixedProduct_unrotated_rayBinding
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) :
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      ∃ (e : {x : Spatial // ‖x‖ = 1}) (R : ℝ), 1 ≤ R ∧
        ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
          R ≤ r → c true - c false = r • e.val →
          nuclearFragmentConfiguration m Y ν false =
            translate (nuclearFragment m ν false) (c false) (Z false) →
          nuclearFragmentConfiguration m Y ν true =
            translate (nuclearFragment m ν true) (c true) (Z true) →
          groundEnergy m Y < fullProductGroundEnergy
            (nuclearFragment m ν false) (Z false) (nuclearFragment m ν true) (Z true)
            (electronicRegionIndices (some ∘ σ) false) := by
  classical
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ : FragmentBindingCondition m₁ (Z false) m₁.electrons :=
    fragmentBindingCondition_of_le_charge m₁ (Z false) le_rfl
  let hb₂ : FragmentBindingCondition m₂ (Z true) m₂.electrons :=
    fragmentBindingCondition_of_le_charge m₂ (Z true) le_rfl
  letI := nonempty_coulombGroundBasisIndices_of_binding m₁ (Z false) hb₁
  letI := nonempty_coulombGroundBasisIndices_of_binding m₂ (Z true) hb₂
  obtain ⟨p, hp, hpMax, ⟨ρ, hρ⟩, hρLead⟩ :=
    exists_maximal_groundCoefficientMixture_axial_moment_order m ν false (Z false)
      (coulombGroundBasisFormOfBinding m₁ (Z false) hb₁) rfl
  obtain ⟨q, hq, hqMax, ⟨τ, hτ⟩, hτLead⟩ :=
    exists_maximal_groundCoefficientMixture_axial_moment_order m ν true (Z true)
      (coulombGroundBasisFormOfBinding m₂ (Z true) hb₂) rfl
  have leftWitness {n : ℕ} (hn : n = m₁.electrons) (hbn : FragmentBindingCondition m₁ (Z false) n) :=
    (groundBasisMixture_axialWitness_congr m ν false (Z false) hn hbn hb₁ p (p + q < 6)).mpr
      ⟨ρ, hρ, fun h => hρLead (by omega) ρ hρ⟩
  have rightWitness {n : ℕ} (hn : n = m₂.electrons) (hbn : FragmentBindingCondition m₂ (Z true) n) :=
    (groundBasisMixture_axialWitness_congr m ν true (Z true) hn hbn hb₂ q (p + q < 6)).mpr
      ⟨τ, hτ, fun h => hτLead (by omega) τ hτ⟩
  by_cases hSize : 6 ≤ p + q
  · obtain ⟨σ, hσ, h₁, h₂, δ, R, hδ, hR, hUpper⟩ :=
      exists_neutralMolecular_mixedProduct_dispersion_margin_rigid_uniform m ν Z hNuc₁ hNuc₂ hStrict
    obtain ⟨ρ', hρ', _⟩ := leftWitness h₁ (fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le)
    obtain ⟨τ', hτ', _⟩ := rightWitness h₂ (fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le)
    let e : {x : Spatial // ‖x‖ = 1} :=
      ⟨thirdAxis.val, by simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property⟩
    refine ⟨σ, hσ, e, R, hR, fun Y c r hr hSep hY₁ hY₂ => ?_⟩
    have hE := hUpper ρ' τ' p q hSize hρ' hτ' 1 1 e Y c r hr hSep
      (by simpa only [rotateConfiguration_one_frame] using hY₁)
      (by simpa only [rotateConfiguration_one_frame] using hY₂)
    by_contra! hNot
    have hNonneg := mul_nonneg (pow_nonneg (zero_le_one.trans (hR.trans hr)) 6) (sub_nonneg.mpr hNot)
    linarith only [hE, hNonneg, hδ]
  · obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hUpper⟩ :=
      exists_neutralMolecular_mixedProduct_leading_upper_rigid_uniform m ν Z hNuc₁ hNuc₂ hStrict
    let S := electronicRegionIndices (some ∘ σ) false
    let b₁ := fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le
    let b₂ := fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le
    let u := coulombGroundBasisFormOfBinding m₁ (Z false) b₁
    let v := coulombGroundBasisFormOfBinding m₂ (Z true) b₂
    obtain ⟨ρ', hρ', hρN⟩ := leftWitness h₁ b₁
    obtain ⟨τ', hτ', hτN⟩ := rightWitness h₂ b₂
    have hSmall : p + q < 6 := by omega
    let k : Fin 4 := ⟨p + q - 2, by omega⟩
    have hDegree : p + q = k.val + 2 := by dsimp [k]; omega
    have hDegree' : p + q = k.succ.succ.val := by simpa only [Fin.val_succ] using hDegree
    have hPos₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
    have hPos₂ : 0 < m.electrons - S.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
    obtain ⟨e, he⟩ := mixedProductBodyFrameCoefficient_exists_negative_direction_of_reference_axial
      m ν (Z false) (Z true) S u v (fun a l => ρ'.coefficient a l) (fun b l => τ'.coefficient b l)
      ρ'.weight τ'.weight k.succ.succ (by simp [Fin.val_succ])
      hPos₁ hPos₂ h₁.le h₂.le
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Z false) b₁)
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Z true) b₂)
      1 1 hDegree' hρ' hτ' (hρN hSmall) (hτN hSmall)
    let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S u v
      (fun a l => ρ'.coefficient a l) (fun b l => τ'.coefficient b l) ρ'.weight τ'.weight k.succ.succ e (1, 1)
    have hP : P < 0 := he
    let R := max r₀ ((C + 1) / (-P))
    have hR : 1 ≤ R := hr₀.trans (le_max_left _ _)
    let e' : {x : Spatial // ‖x‖ = 1} :=
      ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
    refine ⟨σ, hσ, e', R, hR, fun Y c r hr hSep hY₁ hY₂ => ?_⟩
    have hrPos : 0 < r := zero_lt_one.trans_le (hR.trans hr)
    have hmul : C + 1 ≤ r * (-P) :=
      (div_le_iff₀ (neg_pos.mpr hP)).mp ((le_max_right _ _).trans hr)
    have hUpperNegative : P + C / r < 0 := by
      have hRatio : C / r < -P := (div_lt_iff₀ hrPos).mpr (by linarith only [hmul])
      linarith only [hRatio]
    have hE := hUpper ρ' τ' p q k hDegree hρ' hτ' 1 1 e Y c r ((le_max_left _ _).trans hr) hSep
      (by simpa only [rotateConfiguration_one_frame] using hY₁)
      (by simpa only [rotateConfiguration_one_frame] using hY₂)
    by_contra! hNot
    have hNonneg := mul_nonneg (pow_nonneg hrPos.le (k.val + 3)) (sub_nonneg.mpr hNot)
    exact (not_lt_of_ge hNonneg) (hE.trans_lt hUpperNegative)

/-- The same ray binds below the sum of the two physical neutral fragment
energies. The statement has no electronic assignment parameter. -/
theorem exists_groundEnergy_lt_neutralFragmentSum_on_unrotated_ray
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) :
    ∃ (e : {x : Spatial // ‖x‖ = 1}) (R : ℝ), 1 ≤ R ∧
      ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
        R ≤ r → c true - c false = r • e.val →
        (∀ a, nuclearFragmentConfiguration m Y ν a =
          translate (nuclearFragment m ν a) (c a) (Z a)) →
        groundEnergy m Y <
          ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons := by
  obtain ⟨σ, hσ, e, R, hR, hBinding⟩ :=
    exists_neutralMolecular_mixedProduct_unrotated_rayBinding m ν Z hNuc₁ hNuc₂ hStrict
  refine ⟨e, R, hR, fun Y c r hr hSep hY => ?_⟩
  rw [← neutral_fullProductGroundEnergy_eq_fragment_sum m ν Z σ hσ]
  exact hBinding Y c r hr hSep (hY false) (hY true)

end Isomerization
