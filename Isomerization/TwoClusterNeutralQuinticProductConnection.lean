import Isomerization.TwoClusterNeutralQuinticConnection
import Isomerization.GroundMixedNeutralRayBinding
import Isomerization.GroundMixedQuinticReferenceSigns

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

/-- A normalized mixture on the canonical neutral ground basis attains
its first nonzero mean axial charge moment at the given order. -/
def HasNeutralGroundMixtureAxialOrder
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (p : ℕ) : Prop :=
  let f := nuclearFragment m ν side
  let hb := fragmentBindingCondition_of_le_charge f Z (le_rfl : f.electrons ≤ f.electrons)
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z f.electrons))
  let u := coulombGroundBasisFormOfBinding f Z hb
  ∃ ρ : GroundCoefficientMixture I,
    (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν side Z u e d = 0) ∧
    ∃ e ∈ complexNullCone, ρ.axialMoment m ν side Z u e p ≠ 0

open private groundBasisMixture_axialWitness_congr from Isomerization.GroundMixedNeutralRayBinding in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- A strictly preferred neutral two-fragment partition with leading mean
orders summing to five joins every sufficiently distant pair of strict
entries of these fixed shapes. The reference function is the actual
product-mixture Coulomb coefficient. -/
theorem exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_product
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ allocation : ElectronAllocation Bool m.electrons, allocation ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (allocation.val a))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 5)
    (hLeft : HasNeutralGroundMixtureAxialOrder m ν false (Q false) p)
    (hRight : HasNeutralGroundMixtureAxialOrder m ν true (Q true) q) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    TwoClusterStrictFixedShapeConnection m ν Q E := by
  intro E
  obtain ⟨σ, hσ, h₁, h₂, C, R, _, _, hUpper⟩ :=
    exists_neutralMolecular_mixedProduct_leading_upper_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let u := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
  let v := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
  obtain ⟨ρ₀, hρ₀, hρ₀Lead⟩ := hLeft
  obtain ⟨τ₀, hτ₀, hτ₀Lead⟩ := hRight
  obtain ⟨ρ, hρ, hρLead⟩ :=
    (groundBasisMixture_axialWitness_congr m ν false (Q false) h₁ hb₁
      (fragmentBindingCondition_of_le_charge m₁ (Q false) le_rfl) p True).mpr
      ⟨ρ₀, hρ₀, fun _ => hρ₀Lead⟩
  obtain ⟨τ, hτ, hτLead⟩ :=
    (groundBasisMixture_axialWitness_congr m ν true (Q true) h₂ hb₂
      (fragmentBindingCondition_of_le_charge m₂ (Q true) le_rfl) q True).mpr
      ⟨τ₀, hτ₀, fun _ => hτ₀Lead⟩
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
  have hv := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
  let P := mixedProductBodyFrameQuintic m ν (Q false) (Q true) S u v
    (fun a j => ρ.coefficient a j) (fun b j => τ.coefficient b j) ρ.weight τ.weight
  obtain ⟨hP, hConn⟩ := continuous_and_isPathConnected_mixedProductGroundQuintic_of_axial
    m ν (Q false) (Q true) S u v
    (fun a j => ρ.coefficient a j) (fun b j => τ.coefficient b j) ρ.weight τ.weight thirdAxis
    hn₁ hn₂ h₁ h₂ hu hv hp hq hpq hρ hτ (hρLead trivial) (hτLead trivial)
  have hCov (e : UnitSpatialSphere) (V : SpatialSO3) (hV : axis e V = thirdAxis) :
      P thirdAxis (V, V) = P e (1, 1) := by
    simpa only [P, mul_one] using mixedProductBodyFrameQuintic_commonRotation
      m ν (Q false) (Q true) S u v
      (fun a j => ρ.coefficient a j) (fun b j => τ.coefficient b j) ρ.weight τ.weight
      e thirdAxis V (1, 1) hV
  have hEig (e : UnitSpatialSphere) := mixedProductBodyFrameQuintic_axis_flowEigenfunction
    m ν (Q false) (Q true) S u v
    (fun a j => ρ.coefficient a j) (fun b j => τ.coefficient b j) ρ.weight τ.weight
    hn₁ hn₂ h₁.le h₂.le hu hv e (1, 1)
  have hNodal (e : UnitSpatialSphere) := ae_mixedProductBodyFrameQuintic_ne_zero_on_slice
    m ν (Q false) (Q true) S u v
    (fun a j => ρ.coefficient a j) (fun b j => τ.coefficient b j) ρ.weight τ.weight
    hn₁ hn₂ h₁.le h₂.le hu hv μ e (1, 1) hpq hρ hτ (hρLead trivial) (hτLead trivial)
  have hE : E = fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S :=
    fragmentThreshold_eq_neutral_referenceEnergy m ν Q σ hσ hStrict
  have hRefUpper (r : ℝ) (U : SpatialSO3 × SpatialSO3) (Y : Configuration m) (hr : R ≤ r)
      (hLayout : ∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre thirdAxis r a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation U a).toIsometry (Q a))) :
      r ^ (6 : ℕ) * (groundEnergy m Y - E) ≤ P thirdAxis U + C / r := by
    let c := twoClusterCentre thirdAxis r
    have hSep : c true - c false = r • thirdAxis.val := by simp [c, twoClusterCentre]
    rw [hE]
    exact hUpper ρ τ p q (3 : Fin 4) hpq hρ hτ U.1 U.2 thirdAxis Y c r hr hSep
      (hLayout false) (hLayout true)
  exact exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_reference μ
    m ν hν hn Q base hNuc₁ hNuc₂ hStrict P thirdAxis hP hConn hCov hEig hNodal C R hRefUpper

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- The strict connection gives the anchored closed path for the boundary splice. -/
theorem exists_twoCluster_neutralQuintic_fixedShape_connection_of_product
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (i : Fin m.nuclei) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ allocation : ElectronAllocation Bool m.electrons, allocation ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (allocation.val a))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 5)
    (hLeft : HasNeutralGroundMixtureAxialOrder m ν false (Q false) p)
    (hRight : HasNeutralGroundMixtureAxialOrder m ν true (Q true) q) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
      R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
      groundEnergy m Y < E → groundEnergy m W < E →
      JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ E}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  intro E
  exact (exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_product
    μ m ν hν hn Q base hNuc₁ hNuc₂ hStrict hp hq hpq hLeft hRight).anchored_closed i

end Isomerization
