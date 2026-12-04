import Isomerization.GroundMaximalMomentPositiveTests
import Isomerization.NeutralClusterAssignment
import Isomerization.TwoClusterNeutralDipoleConnection
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Metric Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
namespace Isomerization

/-- The canonical neutral ground-space mixtures all have a nonzero
first axial moment after the lower moments vanish. -/
def HasUnavoidableNeutralGroundDipole
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) : Prop :=
  let f := nuclearFragment m ν side
  let hb := fragmentBindingCondition_of_le_charge f Z (le_rfl : f.electrons ≤ f.electrons)
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z f.electrons))
  let u := coulombGroundBasisFormOfBinding f Z hb
  ∀ ρ : GroundCoefficientMixture I,
    (∀ e ∈ complexNullCone, ∀ d < 1, ρ.axialMoment m ν side Z u e d = 0) →
    ∃ e ∈ complexNullCone, ρ.axialMoment m ν side Z u e 1 ≠ 0

set_option maxHeartbeats 5500000 in
/-- Choose a positive definite dipole pencil at a unit direction, on the
actual complete neutral basis at the specified electron count. -/
theorem exists_unit_posDef_dipole_pencil_of_unavoidable_neutral_groundDipole
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (hNuc : 0 < (nuclearFragment m ν side).nuclei)
    {k : ℕ} (hN : k = (nuclearFragment m ν side).electrons)
    (hMax : HasUnavoidableNeutralGroundDipole m ν side Z) :
    let f := nuclearFragment m ν side
    let hb := fragmentBindingCondition_of_le_charge f Z hN.le
    let u := coulombGroundBasisFormOfBinding f Z hb
    ∃ d : UnitSpatialSphere,
      (bodyFrameDipoleGroundPencil m ν side Z 1 u (fun j => (d.val j : ℂ))).PosDef := by
  subst k
  let f := nuclearFragment m ν side
  let hb := fragmentBindingCondition_of_le_charge f Z (le_rfl : f.electrons ≤ f.electrons)
  let u := coulombGroundBasisFormOfBinding f Z hb
  have hPos := nuclearFragment_electrons_pos_of_nuclei_pos m ν side hNuc
  have hu := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding f Z hb
  obtain ⟨d, hd⟩ := exists_posDef_dipole_pencil_of_maximal_axial_order_one m ν side Z u hPos rfl hu hMax
  let w : Spatial := WithLp.toLp 2 d
  have hw : w ≠ 0 := by
    intro he
    have hd₀ : d = 0 := funext fun j => congrArg (fun x : Spatial => x j) he
    rw [bodyFrameDipoleGroundPencil_real_eq_sum, hd₀] at hd
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hd
    obtain ⟨i⟩ := nonempty_coulombGroundBasisIndices_of_binding f Z hb
    have hSingle : (Pi.single i (1 : ℂ) : _ → ℂ) ≠ 0 := by
      intro h
      have hAt := congrFun h i
      simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hAt
    exact (lt_irrefl (0 : ℂ)) (by simpa only [Matrix.zero_mulVec, dotProduct_zero] using hd.2 _ hSingle)
  have hwpos := norm_pos_iff.mpr hw
  let wUnit : Spatial := ‖w‖⁻¹ • w
  have hUnit : ‖wUnit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
  refine ⟨⟨wUnit, mem_sphere_zero_iff_norm.mpr hUnit⟩, ?_⟩
  rw [bodyFrameDipoleGroundPencil_real_eq_sum]
  have hScale := hd.smul (inv_pos.mpr hwpos)
  rw [bodyFrameDipoleGroundPencil_real_eq_sum] at hScale
  simpa only [wUnit, w, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Finset.smul_sum, smul_smul] using hScale

local instance dipoleBoundarySO3Topology : IsTopologicalGroup SpatialSO3 where
  continuous_mul := SpatialSO3.continuous_multiplication
  continuous_inv := SpatialSO3.continuous_inverse

local instance dipoleBoundarySO3Measurable : MeasurableSpace SpatialSO3 := borel SpatialSO3
local instance dipoleBoundarySO3Borel : BorelSpace SpatialSO3 := ⟨rfl⟩

set_option maxHeartbeats 5600000 in
/-- Two fragments with unavoidable ground-state dipoles satisfy the local
boundary splice at equality with their neutral dissociation threshold. -/
theorem exists_twoClusterBoundaryPatch_of_neutral_dipole
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
    HasUnavoidableNeutralGroundDipole m ν false (Z false) →
    HasUnavoidableNeutralGroundDipole m ν true (Z true) →
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro ν Z hStrict hLeft hRight
  have hν : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  have hNuc₁ := relabelNuclearCluster_nuclei_pos x ξ false
  have hNuc₂ := relabelNuclearCluster_nuclei_pos x ξ true
  obtain ⟨σ, hσ, _, _, _, hN₁, hN₂⟩ := exists_neutralClusterAssignment m ν hNuc₁ hNuc₂
  obtain ⟨d₁, hD₁⟩ :=
    exists_unit_posDef_dipole_pencil_of_unavoidable_neutral_groundDipole m ν false (Z false) hNuc₁ hN₁ hLeft
  obtain ⟨d₂, hD₂⟩ :=
    exists_unit_posDef_dipole_pencil_of_unavoidable_neutral_groundDipole m ν true (Z true) hNuc₂ hN₂ hRight
  have hThreshold : fragmentThreshold (nuclearFragment m ν) Z m.electrons = c :=
    (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).trans hLevel
  obtain ⟨Y₀, _, _, _, _, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  let μ : Measure SpatialSO3 := Measure.haar
  have hTarget := exists_twoCluster_neutralDipole_fixedShape_connection_of_pencils_posDef μ m i ν hν Z
    (Y₀ 0) hNuc₁ hNuc₂ hStrict σ hσ hN₁ hN₂ d₁ d₂ hD₁ hD₂
  apply exists_twoClusterBoundaryShellPatch_of_targetConnection x Q hQ ξ
  simpa only [hThreshold] using hTarget

end Isomerization
