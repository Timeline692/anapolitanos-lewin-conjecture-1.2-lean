import Isomerization.GroundNeutralReferenceDirection
import Isomerization.GroundDispersionUniformRotations
import Isomerization.AssignmentReferenceBasis
import Isomerization.GroundMixedAxialReferenceSelection
import Isomerization.RigidNeutralExpansion
import Isomerization.AssignmentNeutralGroundEnergyTransfer
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 14500000 in
/-- At each sufficiently large distance there is a direction where the
exact neutral Dirichlet pair energy has a uniform inverse-sixth margin.
The two body frames stay fixed and the nuclear placement is arbitrary. -/
theorem exists_closePair_neutralSector_reference_margin (m : Molecule)
    (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (σ : Fin m.electrons → Bool)
    (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (h₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons) :
    let E₀ := ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
    ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧ ∀ r ≥ R,
      ∃ e : {e : Spatial // ‖e‖ = 1},
        ∀ (Y : Configuration m) (c : Bool → Spatial),
          c true - c false = r • e.val →
          (∀ a, nuclearFragmentConfiguration m Y ν a =
            translate (nuclearFragment m ν a) (c a) (Q a)) →
          closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c
            (neutralFragmentAllocation m ν)) ≤ E₀ - δ / r ^ (6 : ℕ) := by
  intro E₀
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (j : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ j.1
  let v (j : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j.2
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (j : I × J) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ j.1
  have hv (j : I × J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j.2
  obtain ⟨i₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₁ (Q false) hb₁
  obtain ⟨j₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₂ (Q true) hb₂
  let z : EuclideanSpace ℂ (I × J) := EuclideanSpace.single (i₀, j₀) 1
  have hz : ‖z‖ = 1 := (EuclideanSpace.norm_single (i₀, j₀) (1 : ℂ)).trans norm_one
  let Coordinates (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial) :=
    exists_assignmentRigidGroundBasisCoordinates σ m₁ (Q false) m₂ (Q true) A B c hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le)
  obtain ⟨C, r₀, _, hr₀, hExpansion⟩ := exists_assignmentNeutral_sixthOrder_expansion_rigid_uniform
    m ν σ (Q false) (Q true) hn₁ hn₂ h₁ h₂ u v hu hv Coordinates
  choose Disp hDisp hBound using hExpansion
  obtain ⟨d, hd, hLower⟩ := exists_uniform_positive_assignmentDispersion_rotations
    (m := m) (ν := ν) (σ := σ) (Z₁ := Q false) (Z₂ := Q true) (h₁ := h₁.le) (h₂ := h₂.le) (u := u) (v := v)
    Disp hn₁ hn₂ hDisp (fun A B => Coordinates A B (fun _ => 0))
  let G (Y : Configuration m) (c : Bool → Spatial) (r : ℝ) :=
    closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ))
  have hD₀ : AssignmentNeutralDispersionModel m ν σ (Q false) (Q true) h₁.le h₂.le u v (Disp 1 1) := by
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using hDisp 1 1
  have hBound₀ : AssignmentNeutralExpansionBound m ν σ (Q false) (Q true) u v (Disp 1 1) G C r₀ := by
    simpa only [G, rotateConfiguration_one, rotateClosedForm_one] using hBound 1 1
  let R := max r₀ (2 * C / d)
  have hR : 1 ≤ R := hr₀.trans (le_max_left _ _)
  refine ⟨d / 2, R, by positivity, hR, fun r hr => ?_⟩
  have hrPos : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  obtain ⟨e, he⟩ := exists_nonpos_bodyFrameGroundExteriorPermanent m ν (Q false) (Q true) S
    1 1 u v z hn₁ hn₂ h₁.le h₂.le hu hv r hrPos
  refine ⟨e, fun Y c hSep hShape => ?_⟩
  have hE := hBound₀.fixed_unit_rayleigh_upper hD₀ hn₁ hn₂ hu hv Y c e r
    ((le_max_left _ _).trans hr) hSep (hShape false) (hShape true) z hz
  have hDispLower : d ≤ (Disp 1 1 c e z).re := by
    simpa only [SpatialSO3.toIsometry_one] using hLower c 1 1 e z hz
  have hRay := assignmentNeutralRayleigh_with_error_eq_exteriorPermanent m ν (Q false) (Q true) S
    1 1 u v z hn₁ hn₂ h₁.le h₂.le hu hv e.property hrPos C (Disp 1 1 c e z)
  have hRay₀ :
      assignmentNeutralRayleighValue m ν (Q false) (Q true) S u v e.val r (Disp 1 1 c e) z + C * r⁻¹ ^ 7 =
      bodyFrameGroundExteriorPermanent m ν (Q false) (Q true) S 1 1 u v z (r • e.val) -
        (Disp 1 1 c e z).re / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
    simpa only [assignmentNeutralRayleighValue, rotateConfiguration_one, rotateClosedForm_one] using hRay
  rw [hRay₀, neutral_fullProductGroundEnergy_eq_fragment_sum m ν Q σ hσ] at hE
  have hError : C / r ^ (7 : ℕ) ≤ (d / 2) / r ^ (6 : ℕ) := by
    have hScale : 2 * C ≤ r * d := (div_le_iff₀ hd).mp ((le_max_right _ _).trans hr)
    rw [show C / r ^ (7 : ℕ) = (C / r) / r ^ (6 : ℕ) by field_simp [hrPos.ne']]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hrPos).mpr (by linarith only [hScale])) (by positivity)
  have hGain := div_le_div_of_nonneg_right hDispLower (by positivity : 0 ≤ r ^ (6 : ℕ))
  have hHalf : d / r ^ (6 : ℕ) = 2 * ((d / 2) / r ^ (6 : ℕ)) := by ring
  have hEin : G Y c r - E₀ ≤ bodyFrameGroundExteriorPermanent m ν (Q false) (Q true)
      S 1 1 u v z (r • e.val) - (Disp 1 1 c e z).re / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := hE
  rw [hHalf] at hGain
  have hResult : G Y c r ≤ E₀ - (d / 2) / r ^ (6 : ℕ) := by
    linarith only [hEin, hGain, hError, he]
  simpa only [G, hσ] using hResult

end Isomerization
