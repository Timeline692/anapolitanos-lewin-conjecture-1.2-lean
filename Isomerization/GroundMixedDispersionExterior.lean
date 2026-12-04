import Isomerization.GroundMixedDispersionDominated
import Isomerization.GroundQuinticEnergyReturn

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3
local notation "RigidParameters" => UnitSpatialSphere × Frames

/-- The image of a rigid exterior with a uniform strict inverse-sixth
margin is path connected and lies wholly in the actual strict sublevel. -/
theorem isPathConnected_rigidExterior_below_groundEnergy_of_uniform_margin
    (m : Molecule) {L E δ : ℝ} (hL : 1 ≤ L) (hδ : 0 < δ)
    (Y : Ici L × RigidParameters → Configuration m) (hY : Continuous Y)
    (hMargin : ∀ p, p.1.val ^ (6 : ℕ) * (groundEnergy m (Y p) - E) ≤ -δ) :
    IsPathConnected (range Y) ∧ range Y ⊆ {W | groundEnergy m W < E} := by
  letI : PathConnectedSpace (Ici L) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ici L).isPathConnected ⟨L, mem_Ici.mpr le_rfl⟩)
  letI : PathConnectedSpace UnitSpatialSphere := pathConnectedSpace_unitSpatialSphere
  letI : PathConnectedSpace SpatialSO3 := pathConnectedSpace_spatialSO3
  letI : PathConnectedSpace (Ici L × RigidParameters) :=
    ⟨⟨(⟨L, mem_Ici.mpr le_rfl⟩, thirdAxis, 1, 1)⟩, fun p q =>
      ⟨(PathConnectedSpace.somePath p.1 q.1).prod
        ((PathConnectedSpace.somePath p.2.1 q.2.1).prod
          ((PathConnectedSpace.somePath p.2.2.1 q.2.2.1).prod
            (PathConnectedSpace.somePath p.2.2.2 q.2.2.2)))⟩⟩
  refine ⟨isPathConnected_range hY, ?_⟩
  rintro W ⟨p, rfl⟩
  change groundEnergy m (Y p) < E
  by_contra! hp
  have hr : 0 ≤ p.1.val := (by norm_num : (0 : ℝ) ≤ 1).trans (hL.trans p.1.property)
  have hNonneg : 0 ≤ p.1.val ^ (6 : ℕ) * (groundEnergy m (Y p) - E) :=
    mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr hp)
  linarith only [hNonneg, hMargin p, hδ]

set_option maxHeartbeats 2300000 in
/-- Two strict rays may enter the common all-angle exterior at a
larger shared separation and be joined there in the true sublevel. -/
theorem joinedIn_groundEnergy_via_uniform_rigid_exterior
    (m : Molecule) {L R E δ : ℝ} (hLR : L ≤ R) (hR : 1 ≤ R) (hδ : 0 < δ)
    (Y : Ici L × RigidParameters → Configuration m) (hY : Continuous Y)
    (hMargin : ∀ p, R ≤ p.1.val → p.1.val ^ (6 : ℕ) * (groundEnergy m (Y p) - E) ≤ -δ)
    (r₀ r₁ : Ici L) (U₀ U₁ : RigidParameters)
    (hRay₀ : ∀ r : Ici L, r₀.val ≤ r.val → groundEnergy m (Y (r, U₀)) < E)
    (hRay₁ : ∀ r : Ici L, r₁.val ≤ r.val → groundEnergy m (Y (r, U₁)) < E) :
    JoinedIn {W | groundEnergy m W < E} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  let s := max (max R r₀.val) r₁.val
  have hRs : R ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have h₀s : r₀.val ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have h₁s : r₁.val ≤ s := le_max_right _ _
  let r : Ici L := ⟨s, hLR.trans hRs⟩
  let t : Ici R := ⟨s, hRs⟩
  let lift (p : Ici R × RigidParameters) : Ici L × RigidParameters :=
    (⟨p.1.val, hLR.trans p.1.property⟩, p.2)
  have hLift : Continuous lift := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  obtain ⟨hPath, hBelow⟩ := isPathConnected_rigidExterior_below_groundEnergy_of_uniform_margin
    m hR hδ (Y ∘ lift) (hY.comp hLift) (fun p => hMargin (lift p) p.1.property)
  have hMid : JoinedIn {W | groundEnergy m W < E} (Y (r, U₀)) (Y (r, U₁)) :=
    (hPath.joinedIn (Y (r, U₀)) ⟨(t, U₀), rfl⟩ (Y (r, U₁)) ⟨(t, U₁), rfl⟩).mono hBelow
  have hRadial (a : Ici L) (U : RigidParameters) (ha : a.val ≤ s)
      (hRay : ∀ b : Ici L, a.val ≤ b.val → groundEnergy m (Y (b, U)) < E) :
      JoinedIn {W | groundEnergy m W < E} (Y (a, U)) (Y (r, U)) := by
    have hI : IsPathConnected (Ici a.val) :=
      (convex_Ici a.val).isPathConnected ⟨a.val, mem_Ici.mpr le_rfl⟩
    have hInterval : IsPathConnected {b : Ici L | a.val ≤ b.val} :=
      hI.preimage_coe (Ici_subset_Ici.mpr a.property)
    have hRayMap : Continuous (fun b : Ici L => Y (b, U)) :=
      hY.comp (continuous_id.prodMk continuous_const)
    have hSelf : a.val ≤ a.val := le_rfl
    exact ((hInterval.joinedIn a hSelf r ha).map hRayMap).mono
      (fun _ ⟨b, hb, hEq⟩ => hEq ▸ hRay b hb)
  exact (hRadial r₀ U₀ h₀s hRay₀).trans (hMid.trans (hRadial r₁ U₁ h₁s hRay₁).symm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
/-- Once a normalized neutral ground mixture cancels every retained
permanent term, all labelled configurations in one sufficiently distant
rigid exterior form a path-connected subset of the strict molecular sublevel. -/
theorem exists_neutralMolecular_mixedProduct_dispersion_connected_rigid_exterior
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ d, Configuration (nuclearFragment m ν d))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) :
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let U := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
         let V := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ (L : ℝ) (Y : Ici L × RigidParameters → Configuration m),
           1 ≤ L ∧ Continuous Y ∧
           (∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
             translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
               (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a))) ∧
           ∀ (ρ : GroundCoefficientMixture I) (τ : GroundCoefficientMixture J) (p q : ℕ),
             6 ≤ p + q →
             (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν false (Q false) U e d = 0) →
             (∀ e ∈ complexNullCone, ∀ d < q, τ.axialMoment m ν true (Q true) V e d = 0) →
             IsPathConnected (range Y) ∧ range Y ⊆ {W | groundEnergy m W < E₀}) := by
  obtain ⟨σ, hσ, h₁, h₂, δ, R, hδ, hR, hMargin⟩ :=
    exists_neutralMolecular_mixedProduct_dispersion_margin_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  obtain ⟨L₀, _, Y₀, hY₀, hLayout⟩ := exists_twoClusterDirectionalRigidLayout m ν Q
  let L := max L₀ R
  let F (x : Ici L × RigidParameters) : Ici L₀ × RigidParameters :=
    (⟨x.1.val, (le_max_left L₀ R).trans x.1.property⟩, x.2)
  have hF : Continuous F := ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  have hL : 1 ≤ L := hR.trans (le_max_right _ _)
  refine ⟨σ, hσ, h₁, h₂, L, Y₀ ∘ F, hL, hY₀.comp hF, fun x a => hLayout (F x) a, ?_⟩
  intro ρ τ p q hpq hLeft hRight
  refine isPathConnected_rigidExterior_below_groundEnergy_of_uniform_margin m hL hδ (Y₀ ∘ F) (hY₀.comp hF)
    (fun x => ?_)
  let direction := x.2.1
  let e : {e : Spatial // ‖e‖ = 1} :=
    ⟨direction.val, by simpa only [Metric.mem_sphere, dist_zero_right] using direction.property⟩
  let c := twoClusterCentre direction x.1.val
  have hSep : c true - c false = x.1.val • e.val := by
    simp only [c, e, twoClusterCentre, if_true, Bool.false_eq_true, if_false, sub_zero]
  exact hMargin ρ τ p q hpq hLeft hRight x.2.2.1 x.2.2.2 e (Y₀ (F x)) c x.1.val
    ((le_max_right L₀ R).trans x.1.property) hSep (hLayout (F x) false) (hLayout (F x) true)

end Isomerization
