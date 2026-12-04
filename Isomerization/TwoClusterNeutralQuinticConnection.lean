import Isomerization.GroundNeutralFixedShapeFrozenCap
import Isomerization.GroundNeutralFrozenCapQuinticArc
import Isomerization.GroundNeutralFrozenQuinticEnergyReturn
import Isomerization.TwoClusterStrictReferenceConnection

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
/-- A quintic reference with a uniform physical upper bound and the
negative-set and directional data joins all sufficiently distant strict
entries of the same fixed neutral shapes. -/
theorem exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_reference
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a))
    (P : UnitSpatialSphere → Frames → ℝ) (lab : UnitSpatialSphere)
    (hP : Continuous (P lab)) (hConn : IsPathConnected {U | P lab U < 0})
    (hCov : ∀ e V, axis e V = lab → P lab (V, V) = P e (1, 1))
    (hEig : ∀ e, AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun V => P (axis e V) (1, 1)))
    (hNodal : ∀ e, ∀ᵐ V ∂μ, P (axis e V) (1, 1) ≠ 0) (Cref Rref : ℝ) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    (∀ (r : ℝ) (U : Frames) (Y : Configuration m), Rref ≤ r →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre lab r a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation U a).toIsometry (Q a))) →
      r ^ (6 : ℕ) * (groundEnergy m Y - E) ≤ P lab U + Cref / r) →
    TwoClusterStrictFixedShapeConnection m ν Q E := by
  intro E hRefUpper
  obtain ⟨L₀, _, Y, hY, hShape⟩ := exists_twoClusterRelativeLayout m ν Q base
  obtain ⟨L₁, _, G, hG, hGLayout⟩ := exists_twoClusterDirectionalRigidLayout m ν Q
  let L := max L₁ Rref
  let incl (r : Ici L) : Ici L₁ := ⟨r.val, (le_max_left L₁ Rref).trans r.property⟩
  let F (q : Ici L × (UnitSpatialSphere × Frames)) := G (incl q.1, q.2)
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hF : Continuous F := hG.comp ((hIncl.comp continuous_fst).prodMk continuous_snd)
  have hLayout (q : Ici L × (UnitSpatialSphere × Frames)) (a : Bool) :
      nuclearFragmentConfiguration m (F q) ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre q.2.1 q.1.val a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation q.2.2 a).toIsometry (Q a)) :=
    hGLayout (incl q.1, q.2) a
  have hBound₂ (r : Ici L) (_ : 1 ≤ r.val) (U : Frames) :
      r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (lab, U))) - E) ≤ P lab U + Cref / r.val :=
    hRefUpper r.val U (F (r, (lab, U))) ((le_max_right _ _).trans r.property) (hLayout (r, (lab, U)))
  obtain ⟨Uref, hUref⟩ := (isPathConnected_iff.mp hConn).1
  have hNegRef : P lab Uref < 0 := hUref
  obtain ⟨r, hr⟩ := exists_gt (max L (max 1 (Cref / (-P lab Uref))))
  let rRef : Ici L := ⟨r, (le_max_left _ _).trans hr.le⟩
  have hr₁ : 1 ≤ rRef.val := (le_max_left _ _).trans ((le_max_right _ _).trans hr.le)
  have hError : Cref / rRef.val < -P lab Uref := (div_lt_iff₀ (zero_lt_one.trans_le hr₁)).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ (neg_pos.mpr hNegRef)).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hr)))
  have hEndpoint : P lab Uref + Cref / rRef.val < 0 := by linarith only [hError]
  apply exists_twoCluster_strict_fixedShape_connection_of_sequential_reference m ν Q L₀ Y hShape E
    (F (rRef, (lab, Uref)))
  intro initial hFar hBelow
  have hStart (j : ℕ) : JoinedIn {W | groundEnergy m W < E} (Y (initial j)) (Y (initial j)) :=
    JoinedIn.refl (hBelow j)
  obtain ⟨σ, hσ, h₁, h₂, D, C, B₁, hD, hBound, a, z, seq, _, hz, _, hJoined,
    δ, hδ, T, _, V, hV, hVConn, hCap⟩ :=
    exists_groundNeutral_fixedShape_frozenCap_of_distant_entries m ν hν hn Q hNuc₁ hNuc₂ hStrict
      L₀ Y hY hShape (Y ∘ initial) initial hFar hStart
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (l : I × J) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ l.1
  have hv (l : I × J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v l) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ l.2
  have hCoords : AssignmentZeroCentreGroundCoordinates m ν σ (Q false) (Q true) h₁.le h₂.le u v :=
    exists_assignmentGroundBasisCoordinates σ m₁ (Q false) m₂ (Q true) (fun _ => 0) hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le)
  let dir (e : UnitSpatialSphere) : {e : Spatial // ‖e‖ = 1} :=
    ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
  let trial (s : ℝ) (e : UnitSpatialSphere) :=
    assignmentNeutralRayleighValue m ν (Q false) (Q true) S u v e.val s (D (fun _ => 0) (dir e)) z +
      C * s⁻¹ ^ 7
  let profile (k : Fin 4) (e : UnitSpatialSphere) :=
    neutralRayleighCoefficient m ν (Q false) (Q true) S u v e.val z (D (fun _ => 0) (dir e) z) k
  obtain ⟨k, M, _, hProfile, _, hApprox, e₀, he₀, e, hArc, hNeg⟩ :=
    exists_frozenNeutralCap_quintic_reference_arc μ m ν σ (Q false) (Q true) h₁.le h₂.le hn₁ hn₂ u v hu hv
      D hD hCoords z hz C T δ hδ V hV (isPathConnected_iff.mp hVConn).1 (fun e => P e (1, 1)) hEig hNodal
      (fun s hs e he => (hCap s hs e he).1)
  have hBEq : E = fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S :=
    fragmentThreshold_eq_neutral_referenceEnergy m ν Q σ hσ hStrict
  have hBound₁ (s : Ici L) (hs : B₁ ≤ s.val) (hs₁ : 1 ≤ s.val) (d : UnitSpatialSphere) :
      s.val ^ (k.val + 3) * (groundEnergy m (F (s, (d, (1, 1)))) - E) ≤ profile k d + M / s.val := by
    let c := twoClusterCentre d s.val
    have hc : c true - c false = s.val • (dir d).val := by simp [c, twoClusterCentre, dir]
    have hBodies (b : Bool) : nuclearFragmentConfiguration m (F (s, (d, (1, 1)))) ν b =
        translate (nuclearFragment m ν b) (c b) (Q b) := by
      simpa only [c, twoClusterRotation, ite_self, toIsometry_one, rotateConfiguration_one] using
        hLayout (s, (d, (1, 1))) b
    have h := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv (F (s, (d, (1, 1)))) c (dir d)
      s.val hs hc (hBodies false) (hBodies true) z hz
    rw [show D c (dir d) = D (fun _ => 0) (dir d) from funext (hD.eq_at_zero_centers c (dir d))] at h
    have hUpper : groundEnergy m (F (s, (d, (1, 1)))) - E ≤ trial s.val d := by
      simpa only [hBEq, trial] using h
    have hApprox' : |s.val ^ (k.val + 3) * trial s.val d - profile k d| ≤ M / s.val :=
      hApprox s.val hs₁ d
    exact (mul_le_mul_of_nonneg_left hUpper (pow_nonneg (zero_le_one.trans hs₁) _)).trans
      (by linarith only [(abs_le.mp hApprox').2])
  have hReturn := joinedIn_groundFrozenQuinticReference_of_directionArc_after m ν Q Y hShape F hF hLayout
    E M Cref T B₁ (k.val + 3) a e₀ lab Uref hProfile hP hConn hCov hArc hNeg hNegRef
    (fun s hs => (hCap s hs e₀ he₀).2) hBound₁ hBound₂ rRef hr₁ hEndpoint
  exact ⟨seq 0, (hJoined 0).symm.trans hReturn⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- The strict connection gives the anchored closed path for the boundary splice. -/
theorem exists_twoCluster_neutralQuintic_fixedShape_connection_of_reference
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (m : Molecule) (i : Fin m.nuclei) (ν : Fin m.nuclei → Bool)
    (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a))
    (P : UnitSpatialSphere → Frames → ℝ) (lab : UnitSpatialSphere)
    (hP : Continuous (P lab)) (hConn : IsPathConnected {U | P lab U < 0})
    (hCov : ∀ e V, axis e V = lab → P lab (V, V) = P e (1, 1))
    (hEig : ∀ e, AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun V => P (axis e V) (1, 1)))
    (hNodal : ∀ e, ∀ᵐ V ∂μ, P (axis e V) (1, 1) ≠ 0) (Cref Rref : ℝ) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    (∀ (r : ℝ) (U : Frames) (Y : Configuration m), Rref ≤ r →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre lab r a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation U a).toIsometry (Q a))) →
      r ^ (6 : ℕ) * (groundEnergy m Y - E) ≤ P lab U + Cref / r) →
    ∃ R : ℝ, ∀ (Y W : Configuration m) (cY cW : Bool → Spatial),
      R ≤ dist (cY true) (cY false) → R ≤ dist (cW true) (cW false) →
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (cY a) (Q a)) →
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (cW a) (Q a)) →
      groundEnergy m Y < E → groundEnergy m W < E →
      JoinedIn {X : AnchoredConfiguration m i | groundEnergy m X.val ≤ E}
        (anchorConfiguration i Y) (anchorConfiguration i W) := by
  intro E hRefUpper
  exact (exists_twoCluster_strict_neutralQuintic_fixedShape_connection_of_reference
    μ m ν hν hn Q base hNuc₁ hNuc₂ hStrict P lab hP hConn hCov hEig hNodal Cref Rref hRefUpper).anchored_closed i

end Isomerization
