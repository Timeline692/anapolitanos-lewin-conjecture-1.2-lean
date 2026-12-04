import Isomerization.GroundFrozenDipoleCap
import Isomerization.GroundMixedDipoleEqualReferenceReturn
import Isomerization.GroundNeutralFixedShapeFrozenCap
import Isomerization.GroundNeutralFrozenLabFrameReturn
import Isomerization.RigidSelectedNeutralMolecularExpansion
import Isomerization.GroundFixedLeadingUniformUpper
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
open private axialDipole_nonzero_of_pencil_posDef
  from Isomerization.GroundMixedDipoleEqualReferenceReturn in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 35000000 in
/-- For two strictly neutral fixed shapes with positive definite dipole
tests, all sufficiently distant strict entrances reach a common product
reference in the strict molecular sublevel. -/
theorem exists_twoCluster_strict_neutralDipole_fixedShape_connection_of_pencils_posDef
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
    let u := coulombGroundBasisFormOfBinding (n := S.card) m₁ (Q false)
      (fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le)
    let v := coulombGroundBasisFormOfBinding (n := m.electrons - S.card) m₂ (Q true)
      (fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le)
    ∀ (d₁ d₂ : UnitSpatialSphere),
      (bodyFrameDipoleGroundPencil m ν false (Q false) 1 u (fun j => (d₁.val j : ℂ))).PosDef →
      (bodyFrameDipoleGroundPencil m ν true (Q true) 1 v (fun j => (d₂.val j : ℂ))).PosDef →
      let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
      TwoClusterStrictFixedShapeConnection m ν Q E := by
  intro S m₁ m₂ u v d₁ d₂ hD₁ hD₂ E
  classical
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let U (l : I × J) := u l.1
  let W (l : I × J) := v l.2
  have hn₁ : 0 < S.card := hN₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := hN₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hn : 0 < m.electrons := hn₂.trans_le (Nat.sub_le _ _)
  have hu (l : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) _ l
  have hv (l : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) _ l
  have hU (l : I × J) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (U l) := hu l.1
  have hW (l : I × J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (W l) := hv l.2
  have hEnergy : E = fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S :=
    fragmentThreshold_eq_neutral_referenceEnergy m ν Q σ hσ hStrict
  obtain ⟨C, r₀, hC, _, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform_for_assignment m ν Q hNuc₁ hNuc₂ σ hσ hN₁ hN₂ hStrict
  have hIdentityExpansion : ∃ D,
      AssignmentNeutralDispersionModel m ν σ (Q false) (Q true) hN₁.le hN₂.le U W D ∧
      AssignmentNeutralExpansionBound m ν σ (Q false) (Q true) U W D (fun Y _ _ => groundEnergy m Y) C r₀ := by
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using hExpansion 1 1
  obtain ⟨D, hD, hBound⟩ := hIdentityExpansion
  obtain ⟨M, _, hUpper⟩ := exists_fixed_groundProduct_leading_upper_rigid_uniform m ν σ Q C r₀
    hN₁ hN₂ hn₁ hn₂ hC U W hU hW hExpansion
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
  let lab := d₁
  let dir (e : UnitSpatialSphere) : {e : Spatial // ‖e‖ = 1} :=
    ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
  let H (w : I × J → ℂ) (p : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
    (rotateConfiguration m₁ p.1.toIsometry (Q false)) (rotateConfiguration m₂ p.2.toIsometry (Q true)) S
    (fun l => rotateClosedForm S.card p.1.toIsometry (U l))
    (fun l => rotateClosedForm (m.electrons - S.card) p.2.toIsometry (W l)) w w lab.val 2).re
  have hMain (w : EuclideanSpace ℂ (I × J)) (hw : ‖w‖ = 1) (r : Ici L) (p : Frames) :
      r.val ^ (3 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ H (fun l => w l) p + M / r.val := by
    let c := twoClusterCentre lab r.val
    have hc : c true - c false = r.val • (dir lab).val := by simp [c, twoClusterCentre, dir]
    have h := hUpper w hw (0 : Fin 4) (fun _ _ _ j hj => (Fin.not_lt_zero j hj).elim)
      p.1.toIsometry p.2.toIsometry (dir lab) (F (r, (lab, p))) c r.val
      ((le_max_right _ _).trans r.property) hc (hLayout (r, (lab, p)) false) (hLayout (r, (lab, p)) true)
    rw [hEnergy]
    exact h
  obtain ⟨i₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₁ (Q false)
    (fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le)
  obtain ⟨j₀⟩ := nonempty_coulombGroundBasisIndices_of_binding m₂ (Q true)
    (fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le)
  let z₁ : EuclideanSpace ℂ I := EuclideanSpace.single i₀ 1
  let z₂ : EuclideanSpace ℂ J := EuclideanSpace.single j₀ 1
  have hNorm₁ : ‖z₁‖ = 1 := (EuclideanSpace.norm_single i₀ (1 : ℂ)).trans norm_one
  have hNorm₂ : ‖z₂‖ = 1 := (EuclideanSpace.norm_single j₀ (1 : ℂ)).trans norm_one
  let z (_ : Unit) (l : I) := z₁ l
  let w (_ : Unit) (l : J) := z₂ l
  have hz (a : Unit) : z a ≠ 0 := by
    intro h
    have hzero : z₁ = 0 := PiLp.ext fun l => congrFun h l
    rw [hzero, norm_zero] at hNorm₁
    exact zero_ne_one hNorm₁
  have hw (a : Unit) : w a ≠ 0 := by
    intro h
    have hzero : z₂ = 0 := PiLp.ext fun l => congrFun h l
    rw [hzero, norm_zero] at hNorm₂
    exact zero_ne_one hNorm₂
  let α : Unit → ℝ := fun _ => 1
  let β : Unit → ℝ := fun _ => 1
  have hα (a : Unit) : 0 ≤ α a := zero_le_one
  have hβ (a : Unit) : 0 ≤ β a := zero_le_one
  have hSum₁ : ∑ a, α a = 1 := by simp [α]
  have hSum₂ : ∑ a, β a = 1 := by simp [β]
  let P := mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v z w α β 2 lab
  have hLead₁ := axialDipole_nonzero_of_pencil_posDef m ν false (Q false) u hn₁ hN₁.le hu
    z hz α hα hSum₁ d₁.val hD₁
  have hLead₂ := axialDipole_nonzero_of_pencil_posDef m ν true (Q true) v hn₂ hN₂.le hv
    w hw β hβ hSum₂ d₂.val hD₂
  obtain ⟨hP, hConn⟩ := mixedProductGroundQuadratic_dipoleDipole_of_axial
    m ν (Q false) (Q true) S u v z w α β lab hn₁ hn₂ hN₁ hN₂ hu hv hLead₁ hLead₂
  let zRef : EuclideanSpace ℂ (I × J) := WithLp.toLp 2 (fun l : I × J => z₁ l.1 * z₂ l.2)
  have hzRef : ‖zRef‖ = 1 := by
    dsimp only [zRef]
    rw [norm_productCoefficient, hNorm₁, hNorm₂, mul_one]
  have hRefEq (p : Frames) : P p = H (fun l => zRef l) p := by
    simp [P, H, mixedProductBodyFrameCoefficient, α, β, z, w, zRef, m₁, m₂, U, W]
    rfl
  have hRefUpper (r : Ici L) (_ : 1 ≤ r.val) (p : Frames) :
      r.val ^ (3 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ P p + M / r.val := by
    rw [hRefEq]
    exact hMain zRef hzRef r p
  obtain ⟨pRef, hpRef⟩ := (isPathConnected_iff.mp hConn).1
  have hNegRef : P pRef < 0 := hpRef
  obtain ⟨r, hr⟩ := exists_gt (max L (max 1 (M / (-P pRef))))
  let rRef : Ici L := ⟨r, (le_max_left _ _).trans hr.le⟩
  have hrRef : 1 ≤ rRef.val := (le_max_left _ _).trans ((le_max_right _ _).trans hr.le)
  have hError : M / rRef.val < -P pRef := (div_lt_iff₀ (zero_lt_one.trans_le hrRef)).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hNegRef)).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hr)))
  have hEndpoint : P pRef + M / rRef.val < 0 := by linarith only [hError]
  apply exists_twoCluster_strict_fixedShape_connection_of_sequential_reference m ν Q L₀ Y hShape E
    (F (rRef, (lab, pRef)))
  intro initial hFar hBelow
  obtain ⟨a, frozen, seq, _, hFrozen, _, hJoined, δ, hδ, T, _, V, hV, hVConn, hCap⟩ :=
    exists_groundNeutral_fixedShape_frozenCap_of_distant_entries_for_assignment m ν hν hn Q hNuc₁ hNuc₂ hStrict
      σ hσ hN₁ hN₂ D C r₀ hD hBound L₀ Y hY hShape (Y ∘ initial) initial hFar
      (fun j => JoinedIn.refl (hBelow j))
  obtain ⟨e₀, he₀, ψ, hψNorm, hNeg⟩ := exists_negative_groundDipole_trial_on_frozen_cap
    m ν (Q false) (Q true) S u v hn₁ hn₂ hN₁ hN₂ hu hv d₁ d₂ hD₁ hD₂
      hV (isPathConnected_iff.mp hVConn).1 frozen hFrozen (fun e => D (fun _ => 0) (dir e) frozen)
      C T δ hδ (fun r hr e he => (hCap r hr e he).1)
  have hψ : (fun l => ψ l) ≠ 0 := by
    intro h
    have hzero : ψ = 0 := PiLp.ext fun l => congrFun h l
    rw [hzero, norm_zero] at hψNorm
    exact zero_ne_one hψNorm
  obtain ⟨A, hA⟩ := axis_surjective e₀ lab
  have hLab : A.toIsometry e₀.val = lab.val := congrArg Subtype.val hA
  have hStart : H (fun l => ψ l) (A, A) < 0 := by
    have hCov := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν (Q false) (Q true) S
      1 1 A.toIsometry U W (fun l => ψ l) (fun l => ψ l) e₀.val 2
    simp only [mul_one, hLab, rotateConfiguration_one, rotateClosedForm_one] at hCov
    exact (congrArg Complex.re hCov).trans_lt hNeg
  obtain ⟨p, hLeft, hp⟩ := exists_joinedIn_groundMixedDipoleReference_of_pencils_posDef
    m ν Q S u v (fun l => ψ l) hψ z hz w hw α β hα hβ hSum₁ hSum₂ lab d₁ d₂
      hn₁ hn₂ hN₁ hN₂ hu hv hD₁ hD₂ μ (A, A) hStart
  have hRight := hConn.joinedIn p hp pRef hNegRef
  have hH := bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground m ν (Q false) (Q true)
    S U W (fun l => ψ l) (fun l => ψ l) lab.val hn₁ hn₂ hN₁ hN₂ hU hW
  have hReturn := joinedIn_groundFrozenReference_of_labFrameArcs m ν Q Y hShape F hF hLayout
    E M M T r₀ 3 3 a e₀ lab A hA pRef hH.continuous_f hP hLeft hRight
    (fun r hr => (hCap r hr e₀ he₀).2) (fun r _ _ p => hMain ψ hψNorm r p) hRefUpper
    rRef hrRef hEndpoint
  exact ⟨seq 0, (hJoined 0).symm.trans hReturn⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- The strict connection gives the anchored closed path for the boundary splice. -/
theorem exists_twoCluster_neutralDipole_fixedShape_connection_of_pencils_posDef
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
    let u := coulombGroundBasisFormOfBinding (n := S.card) m₁ (Q false)
      (fragmentBindingCondition_of_le_charge m₁ (Q false) hN₁.le)
    let v := coulombGroundBasisFormOfBinding (n := m.electrons - S.card) m₂ (Q true)
      (fragmentBindingCondition_of_le_charge m₂ (Q true) hN₂.le)
    ∀ (d₁ d₂ : UnitSpatialSphere),
      (bodyFrameDipoleGroundPencil m ν false (Q false) 1 u (fun j => (d₁.val j : ℂ))).PosDef →
      (bodyFrameDipoleGroundPencil m ν true (Q true) 1 v (fun j => (d₂.val j : ℂ))).PosDef →
      let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
      ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
        R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
        (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
        groundEnergy m Y < E → groundEnergy m W < E →
        JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ E}
          (anchorConfiguration i Y) (anchorConfiguration i W) := by
  intro S m₁ m₂ u v d₁ d₂ hD₁ hD₂ E
  exact (exists_twoCluster_strict_neutralDipole_fixedShape_connection_of_pencils_posDef
    μ m ν hν Q base hNuc₁ hNuc₂ hStrict σ hσ hN₁ hN₂ d₁ d₂ hD₁ hD₂).anchored_closed i

end Isomerization
