import Isomerization.GroundFrozenOctupoleDipoleCap
import Isomerization.GroundFrozenLowerMixedProductReturn
import Isomerization.GroundFrozenQuarticOctupoleDipoleReturn
import Isomerization.GroundDipoleKernelCubicTrial
import Isomerization.GroundMultipoleNegativeNormalization
import Isomerization.GroundNeutralFixedShapeFrozenCap
import Isomerization.GroundSelectedMixedLeadingUniformUpper
import Isomerization.RigidSelectedNeutralMolecularExpansion
import Isomerization.TwoClusterStrictReferenceConnection

open Filter MeasureTheory Metric Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
set_option warningAsError true
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
/-- At maximal neutral moment orders three and one, sufficiently distant
fixed-shape entrances connect through the strict threshold sublevel. -/
theorem exists_twoCluster_strict_neutralOctupoleDipole_fixedShape_connection_of_maximal_orders
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a))
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (hN₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hN₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
    let u := coulombGroundBasisFormOfBinding m₁ (Q false)
      (fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le)
    let v := coulombGroundBasisFormOfBinding m₂ (Q true)
      (fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le)
    ∀ (ρ : GroundCoefficientMixture I),
    (∀ e ∈ complexNullCone, ∀ d < 3, ρ.axialMoment m ν false (Q false) u e d = 0) →
    (∀ ω : GroundCoefficientMixture I,
      (∀ e ∈ complexNullCone, ∀ d < 3, ω.axialMoment m ν false (Q false) u e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν false (Q false) u e 3 ≠ 0) →
    (∀ ω : GroundCoefficientMixture J,
      (∀ e ∈ complexNullCone, ∀ d < 1, ω.axialMoment m ν true (Q true) v e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν true (Q true) v e 1 ≠ 0) →
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    TwoClusterStrictFixedShapeConnection m ν Q E := by
  intro S m₁ m₂ I J u v ρ hρ hMax₃ hMax₁ E
  classical
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le
  let U (l : I × J) := u l.1
  let W (l : I × J) := v l.2
  have hn₁ : 0 < S.card := hN₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := hN₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hn : 0 < m.electrons := hn₂.trans_le (Nat.sub_le _ _)
  have hu (l : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ l
  have hv (l : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ l
  have hOrth : Orthonormal ℂ (fun l => formEmbedding S.card (u l)) := by
    change Orthonormal ℂ (fun l : I => formEmbedding S.card
      (coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ l))
    simpa only [formEmbedding_coulombGroundBasisFormOfBinding] using
      coulombGroundBasisVectorOfBinding_orthonormal m₁ (Q false) hb₁
  let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
  have hEnergy : E = E₀ := fragmentThreshold_eq_neutral_referenceEnergy m ν Q σ hσ hStrict
  obtain ⟨j₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₂ (Q true) hb₂
  let τ : GroundCoefficientMixture J :=
    ⟨1, fun _ => 1, fun _ => EuclideanSpace.single j₀ 1, fun _ => zero_le_one, by simp, fun _ => by simp⟩
  have hτ (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (j : ℕ) (hj : j < 1) :
      τ.axialMoment m ν true (Q true) v e j = 0 := by
    obtain rfl : j = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v τ.weight (fun l t => τ.coefficient l t) e hN₂
  have hLead₁ := hMax₃ ρ hρ
  have hLead₂ := hMax₁ τ hτ
  obtain ⟨d, hDTest⟩ := exists_posDef_dipole_pencil_of_maximal_axial_order_one
    m ν true (Q true) v hn₂ hN₂ hv hMax₁
  obtain ⟨C, r₀, hC, _, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform_for_assignment m ν Q
      hNuc₁ hNuc₂ σ hσ hN₁ hN₂ hStrict
  have hIdentityExpansion : ∃ D,
      AssignmentNeutralDispersionModel m ν σ (Q false) (Q true) hN₁.le hN₂.le U W D ∧
      AssignmentNeutralExpansionBound m ν σ (Q false) (Q true) U W D (fun Y _ _ => groundEnergy m Y) C r₀ := by
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using hExpansion 1 1
  obtain ⟨D, hD, hBound⟩ := hIdentityExpansion
  obtain ⟨C₂, _, hUpper⟩ := exists_selected_groundMixedProduct_leading_upper_rigid_uniform
    m ν σ Q C r₀ hN₁ hN₂ hn₁ hn₂ hC u v hu hv hExpansion
  obtain ⟨L₀, _, Y, hY, hShape⟩ := exists_twoClusterRelativeLayout m ν Q base
  obtain ⟨L₁, _, G, hG, hLayoutG⟩ := exists_twoClusterDirectionalRigidLayout m ν Q
  let L := max L₁ r₀
  let incl (r : Ici L) : Ici L₁ := ⟨r.val, (le_max_left L₁ r₀).trans r.property⟩
  let F (p : Ici L × (UnitSpatialSphere × Frames)) := G (incl p.1, p.2)
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hF : Continuous F := hG.comp ((hIncl.comp continuous_fst).prodMk continuous_snd)
  have hLayout (p : Ici L × (UnitSpatialSphere × Frames)) (a : Bool) :
      nuclearFragmentConfiguration m (F p) ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)) :=
    hLayoutG (incl p.1, p.2) a
  let lab : UnitSpatialSphere := ⟨dipoleDirectionAxis 0, mem_sphere_zero_iff_norm.mpr (norm_dipoleDirectionAxis 0)⟩
  let dir (e : UnitSpatialSphere) : {e : Spatial // ‖e‖ = 1} := ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
  let P := mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v
    (fun l t => ρ.coefficient l t) (fun l t => τ.coefficient l t) ρ.weight τ.weight 4 lab
  obtain ⟨_, hConn⟩ := continuous_and_isPathConnected_mixedProductGroundQuartic_octupoleDipole_of_axial m ν (Q false) (Q true) S u v
    (fun l t => ρ.coefficient l t) (fun l t => τ.coefficient l t) ρ.weight τ.weight lab
    hn₁ hn₂ hN₁ hN₂ hu hv hρ hLead₁ hLead₂
  obtain ⟨pRef, hpRef⟩ := (isPathConnected_iff.mp hConn).1
  have hNegRef : P pRef < 0 := hpRef
  obtain ⟨r, hr⟩ := exists_gt (max L (max 1 (C₂ / (-P pRef))))
  let rRef : Ici L := ⟨r, (le_max_left _ _).trans hr.le⟩
  have hrRef : 1 ≤ rRef.val := (le_max_left _ _).trans ((le_max_right _ _).trans hr.le)
  have hError : C₂ / rRef.val < -P pRef := (div_lt_iff₀ (zero_lt_one.trans_le hrRef)).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hNegRef)).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hr)))
  have hEndpoint : P pRef + C₂ / rRef.val < 0 := by linarith only [hError]
  have hRefUpper (r : Ici L) (_ : 1 ≤ r.val) (p : Frames) :
      r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E₀) ≤ P p + C₂ / r.val := by
    let c := twoClusterCentre lab r.val
    have hc : c true - c false = r.val • lab.val := by simp [c, twoClusterCentre]
    exact hUpper ρ τ 3 1 (2 : Fin 4) (by decide) hρ hτ p.1 p.2 lab (F (r, (lab, p))) c r.val
      ((le_max_right _ _).trans r.property) hc (hLayout (r, (lab, p)) false) (hLayout (r, (lab, p)) true)
  apply exists_twoCluster_strict_fixedShape_connection_of_sequential_reference m ν Q L₀ Y hShape E (F (rRef, (lab, pRef)))
  intro initial hFar hBelow
  obtain ⟨a, frozen, seq, _, hFrozen, _, hJoined, δ, hδ, T, _, V, hV, hVConn, hCap⟩ :=
    exists_groundNeutral_fixedShape_frozenCap_of_distant_entries_for_assignment m ν hν hn Q hNuc₁ hNuc₂ hStrict
      σ hσ hN₁ hN₂ D C r₀ hD hBound L₀ Y hY hShape (Y ∘ initial) initial hFar
      (fun j => JoinedIn.refl (hBelow j))
  have hCap₀ (r : ℝ) (hr : max T 1 < r) (e : UnitSpatialSphere) (he : e ∈ V) :=
    ((hCap r ((le_max_left _ _).trans_lt hr) e he).1).trans
      (neg_nonpos.mpr (div_nonneg hδ.le (pow_nonneg (zero_le_one.trans ((le_max_right _ _).trans hr.le)) _)))
  have hAnchor (e : UnitSpatialSphere) (he : e ∈ V) (r : ℝ) (hr : T < r) :
      JoinedIn {Z | groundEnergy m Z < E₀} a (Y (r • e.val)) := by
    rw [← hEnergy]
    exact (hCap r hr e he).2
  have hReturn : JoinedIn {Z | groundEnergy m Z < E₀} a (F (rRef, (lab, pRef))) := by
    rcases exists_negative_groundTrial_on_frozen_cap_of_maximal_orders_three_one
      m ν (Q false) (Q true) S u v hn₁ hn₂ hN₁ hN₂ hu hv hOrth hMax₃ ρ hρ
        d hDTest hV (isPathConnected_iff.mp hVConn).1 frozen hFrozen (fun e => D (fun _ => 0) (dir e) frozen)
        C (max T 1) hCap₀ with ⟨e, he, w, hw⟩ | hCompressed
    · obtain ⟨ψ, hψ, hNeg⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient
        m ν (Q false) (Q true) S U W w e.val 2 hw
      exact joinedIn_groundFrozenLower_mixedProductReference μ m ν σ Q hN₁ hN₂ hn₁ hn₂ u v hu hv ρ τ
        3 1 (by decide) (by decide) 2 (by decide) (by decide) hρ hτ hLead₁ hLead₂
        C r₀ hC hExpansion Y hShape F hF hLayout a T e lab 0 (by decide) (by decide) ψ hψ hNeg (hAnchor e he)
        (fun _ _ _ j hj => (Fin.not_lt_zero j hj).elim) hConn C₂ pRef rRef hrRef hNegRef hEndpoint hRefUpper
    · rcases hCompressed with ⟨k, W₁, hW₁, hDipole, huK, e, he, w, hw⟩ |
        ⟨k, W₁, hW₁, hDipole, hQuadrupole, huK, e, he, w, hw⟩
      · let uK (i : Fin k) := ∑ j, W₁ j i • u j
        obtain ⟨ψ, hψ, hNeg⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient
          m ν (Q false) (Q true) S (fun l : Fin k × J => uK l.1) (fun l => v l.2) w e.val 3 hw
        obtain ⟨ψA, hψA, hNegA, hVanishing⟩ := exists_ambient_cubicTrial_of_dipoleKernel
          m ν (Q false) (Q true) S u v uK W₁ hn₁ hn₂ hN₁ hN₂ hu hv huK hW₁ (fun _ => rfl)
          hDipole ψ hψ e hNeg
        exact joinedIn_groundFrozenLower_mixedProductReference μ m ν σ Q hN₁ hN₂ hn₁ hn₂ u v hu hv ρ τ
          3 1 (by decide) (by decide) 2 (by decide) (by decide) hρ hτ hLead₁ hLead₂
          C r₀ hC hExpansion Y hShape F hF hLayout a T e lab 1 (by decide) (by decide) ψA hψA hNegA (hAnchor e he)
          hVanishing hConn C₂ pRef rRef hrRef hNegRef hEndpoint hRefUpper
      · let uK (i : Fin k) := ∑ j, W₁ j i • u j
        obtain ⟨ψ, hψ, hNeg⟩ := exists_unit_negative_bodyFrameMultipoleMatrixCoefficient
          m ν (Q false) (Q true) S (fun l : Fin k × J => uK l.1) (fun l => v l.2) w e.val 4 hw
        exact joinedIn_groundFrozenQuartic_octupoleDipoleReference μ m ν σ Q hN₁ hN₂ hn₁ hn₂ u v uK W₁ hu hv
          huK hW₁ (fun _ => rfl) hDipole hQuadrupole ρ τ hMax₃ hMax₁ hρ
          C r₀ hC hExpansion Y hShape F hF hLayout a T e lab ψ hψ hNeg
          (hAnchor e he) C₂ pRef rRef hrRef hNegRef hEndpoint hRefUpper
  rw [← hEnergy] at hReturn
  exact ⟨seq 0, (hJoined 0).symm.trans hReturn⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- The strict connection gives the anchored closed path for the boundary splice. -/
theorem exists_twoCluster_neutralOctupoleDipole_fixedShape_connection_of_maximal_orders
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (i : Fin m.nuclei) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a))
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (hN₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hN₂ : m.electrons - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
    let u := coulombGroundBasisFormOfBinding m₁ (Q false)
      (fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le)
    let v := coulombGroundBasisFormOfBinding m₂ (Q true)
      (fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le)
    ∀ (ρ : GroundCoefficientMixture I),
    (∀ e ∈ complexNullCone, ∀ d < 3, ρ.axialMoment m ν false (Q false) u e d = 0) →
    (∀ ω : GroundCoefficientMixture I,
      (∀ e ∈ complexNullCone, ∀ d < 3, ω.axialMoment m ν false (Q false) u e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν false (Q false) u e 3 ≠ 0) →
    (∀ ω : GroundCoefficientMixture J,
      (∀ e ∈ complexNullCone, ∀ d < 1, ω.axialMoment m ν true (Q true) v e d = 0) →
      ∃ e ∈ complexNullCone, ω.axialMoment m ν true (Q true) v e 1 ≠ 0) →
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
      R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
      groundEnergy m Y < E → groundEnergy m W < E →
      JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ E}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  intro S m₁ m₂ I J u v ρ hρ hMax₃ hMax₁ E
  exact (exists_twoCluster_strict_neutralOctupoleDipole_fixedShape_connection_of_maximal_orders
    μ m ν hν Q base hNuc₁ hNuc₂ hStrict σ hσ hN₁ hN₂ ρ hρ hMax₃ hMax₁).anchored_closed i

end Isomerization
