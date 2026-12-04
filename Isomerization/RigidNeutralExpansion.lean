import Isomerization.AssignmentNeutralExpansion
import Isomerization.RigidAssignmentSource
import Isomerization.RigidMultipoleEnergy
import Isomerization.RigidHighBlockCalibration
import Isomerization.RigidAssignmentTrialEnergies
import Isomerization.RigidAssignmentHighEnergyPerturbation

open scoped InnerProductSpace
noncomputable section
namespace Isomerization

set_option maxHeartbeats 12000000 in
/-- The neutral occupation energy has one sixth-order expansion remainder
constant and one separation threshold for all independent rigid motions. -/
theorem exists_assignmentNeutral_sixthOrder_expansion_rigid_uniform {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hCoords : ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial),
      let S := electronicRegionIndices (some ∘ σ) false
      let Y₁ := translate (nuclearFragment m ν false) (c false) (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      let Y₂ := translate (nuclearFragment m ν true) (c true) (rotateConfiguration (nuclearFragment m ν true) B Z₂)
      let hb₁ := fragmentBindingCondition_of_le_charge (nuclearFragment m ν false) Y₁ h₁.le
      let hb₂ := fragmentBindingCondition_of_le_charge (nuclearFragment m ν true) Y₂ h₂.le
      ∃ a : PiLp 2 (fun _ : ι => ℂ) ≃ₗᵢ[ℂ]
          fullProductAmbientGroundSpan (nuclearFragment m ν false) Y₁ (nuclearFragment m ν true) Y₂ S hb₁ hb₂,
        ∀ z, (a z).val = assignmentGroundProductSum σ c Finset.univ (fun i => z i)
          (fun i => rotateClosedForm S.card A (u i)) (fun i => rotateClosedForm (n - S.card) B (v i))) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      let ZA := rotateConfiguration m₁ A Z₁
      let ZB := rotateConfiguration m₂ B Z₂
      let uA (i : ι) := rotateClosedForm S.card A (u i)
      let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
      ∃ dispersion, AssignmentNeutralDispersionModel m ν σ ZA ZB h₁.le h₂.le uA vB dispersion ∧
        AssignmentNeutralExpansionBound m ν σ ZA ZB uA vB dispersion
          (fun Y c r => closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c
            (clusterAssignmentAllocation σ))) C r₀ := by
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let X := PiLp 2 (fun _ : ι => ℂ)
  let H := FermionAmbientL2 n
  let Directions := {e : Spatial // ‖e‖ = 1}
  let d₁ := fragmentShapeDipole m ν false Z₁
  let d₂ := fragmentShapeDipole m ν true Z₂
  obtain ⟨C₁, A₁, M, g, R₁, hC₁, _, hM, hg, _, hHigh⟩ :=
    exists_highBlockBundle_rigid_uniform m₁ Z₁ m₂ Z₂ S hn₁ hn₂ h₁.le h₂.le d₁ d₂ u v hu hv
  obtain ⟨I, rShift, hI, hPerturbation⟩ :=
    exists_assignmentHighEnergyPerturbation_rigid_uniform m ν σ Z₁ Z₂ hn₁ hn₂ h₁.le h₂.le hg
  obtain ⟨As, Bs, hAs, hBs, hPackage⟩ :=
    exists_assignmentSourcePackageAt_rigid_uniform m ν Z₁ Z₂ σ hn₁ hn₂ h₁ h₂ u v hu hv M
  let B₁ := assignmentHighSchurErrorConst As Bs M I g C₁
  have hB₁ : 0 ≤ B₁ := assignmentHighSchurErrorConst_nonneg _ _ _ _ _ _ hAs hBs hM hI hg hC₁
  obtain ⟨M₁, rMass, hM₁, hrMass, hLift⟩ :=
    exists_assignmentCutoffLift_gram_control_rigid_uniform m₁ Z₁ m₂ Z₂ σ S rfl
      hn₁ hn₂ h₁.le h₂.le (4 / 5) (by norm_num)
  obtain ⟨D, hD, hDec⟩ := exists_assignmentGroundProductSum_decoupled_cutoff_le_inv_seventh_rigid_uniform
    (ι := ι) σ m₁ Z₁ m₂ Z₂ hn₁ hn₂ h₁.le h₂.le (τ := 4 / 5) (by norm_num)
  obtain ⟨L, hL, hCross⟩ :=
    exists_assignmentNeutral_physical_cross_sub_multipoleForm_rigid_uniform m ν Z₁ Z₂ σ
      u v hn₁ hn₂ h₁ h₂ hu hv
  obtain ⟨rNe, _, hNe⟩ := exists_assignmentTrialEnergies_nonempty_rigid_uniform m ν σ Z₁ Z₂
  obtain ⟨g₀, hg₀, hGap⟩ := exists_boundDecoupledFragmentProductGap_rigid_uniform m₁ Z₁ m₂ Z₂ S
    (fragmentBindingCondition_of_le_charge m₁ Z₁ h₁.le)
    (fragmentBindingCondition_of_le_charge m₂ Z₂ h₂.le)
  let r₀ := max (10 * sourceScale m ν Z₁ Z₂) (max ((5 / 4) * R₁) (max rShift (max rMass rNe)))
  have hLower₁ : 10 * sourceScale m ν Z₁ Z₂ ≤ r₀ := le_max_left _ _
  have hLower₂ : (5 / 4) * R₁ ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hLower₃ : rShift ≤ r₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLower₄ : rMass ≤ r₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hLower₅ : rNe ≤ r₀ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hr₀ : 1 ≤ r₀ := hrMass.trans hLower₄
  refine ⟨D + L + I * M₁ + B₁, r₀, by positivity, hr₀, ?_⟩
  intro A B
  let ZA := rotateConfiguration m₁ A Z₁
  let ZB := rotateConfiguration m₂ B Z₂
  let uA (i : ι) := rotateClosedForm S.card A (u i)
  let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
  have huA (i : ι) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ A (u i) (hu i)
  have hvB (i : ι) : IsClosedFragmentGroundMinimizer m₂ ZB (n - S.card) (vB i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ B (v i) (hv i)
  have hHighC : HighBlockBundleC m₁ ZA m₂ ZB S h₁.le h₂.le
      (fragmentShapeDipole m ν false ZA) (fragmentShapeDipole m ν true ZB) uA vB C₁ A₁ M g R₁ := by
    rw [fragmentShapeDipole_rotate m ν false Z₁ A, fragmentShapeDipole_rotate m ν true Z₂ B]
    exact highBlockBundleC_of_bundle (hHigh A B)
  let Y₁ (c : Bool → Spatial) := translate m₁ (c false) ZA
  let Y₂ (c : Bool → Spatial) := translate m₂ (c true) ZB
  let hb₁c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₁ (Y₁ c) h₁.le
  let hb₂c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₂ (Y₂ c) h₂.le
  let Q (c : Bool → Spatial) := fullProductGroundComplementFormDomain m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c)
  let E₀ := fullProductGroundEnergy m₁ ZA m₂ ZB S
  let dA := fragmentShapeDipole m ν false ZA
  let dB := fragmentShapeDipole m ν true ZB
  obtain ⟨_, M₂, _, hM₂, hSource⟩ := exists_uniform_groundDipoleSource_scaledCutoff_invRadius
    m₁ ZA m₂ ZB S hn₁ hn₂ h₁.le h₂.le dA dB uA vB huA hvB
  have hW (c : Bool → Spatial) (e : Directions) : ∃ W : X →L[ℂ] H,
      AssignmentReferenceDipoleSource S (fun i => if i ∈ S then c false else c true) e.val dA dB uA vB W := by
    let cpos : Positions n := fun i => if i ∈ S then c false else c true
    choose f hf hNorm _ using hSource cpos e.val e.property.le
    obtain ⟨W, hEq, _⟩ := exists_groundDipoleSourceContinuousLinearMap S cpos e.val dA dB uA vB f hf hM₂ hNorm
    exact ⟨W, fun z s => (hEq z).symm ▸ hf z s⟩
  choose W hW using hW
  have hEnergy (c : Bool → Spatial) : fullProductGroundEnergy m₁ (Y₁ c) m₂ (Y₂ c) S = E₀ := by
    simp only [E₀, fullProductGroundEnergy, Y₁, Y₂, fragmentGroundEnergy_translate]
  have hU (c : Bool → Spatial) : ∃ U : H →L[ℂ] Q c,
      AssignmentReferenceWeakInverse m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c) E₀ U := by
    obtain ⟨U, hEq, _⟩ := exists_fullDecoupledAmbientReducedInverse_of_gap m₁ (Y₁ c) m₂ (Y₂ c)
      S (hb₁c c) (hb₂c c) hg₀ (hGap A B (c false) (c true) (hb₁c c) (hb₂c c))
    exact ⟨U, (hEnergy c) ▸ hEq⟩
  choose U hU using hU
  let dispersion (c : Bool → Spatial) (e : Directions) (z : X) :=
    inner ℂ (W c e z) (fullProductAmbientEmbedding S (U c (W c e z)).val)
  refine ⟨dispersion, fun c e => ⟨W c e, U c, hW c e, hU c, fun _ => rfl⟩,
    by positivity, hr₀, ?_⟩
  intro Y c e r hr hc hY₁ hY₂
  have hScale : 10 * sourceScale m ν ZA ZB ≤ r := by
    rw [sourceScale_rotate m ν Z₁ Z₂ A B]
    exact hLower₁.trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hr₀.trans hr)
  let hGeo := clusterAssignment_tenth_geometry c e.val hrPos e.property hc
  have hR : R₁ ≤ 8 * (r / 10) := by linarith only [hLower₂.trans hr]
  have hρ : (8 * (r / 10)) / 8 ≤ r / 10 := by linarith
  let q := clusterAssignmentAllocation σ
  let E := fullProductGroundEnergy m₁ (Y₁ c) m₂ (Y₂ c) S
  let G := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q)
  have hne := hNe A B c Y e.val r (hLower₅.trans hr) e.property hc hY₁ hY₂
  have hNear j := (dist_le_sourceScale m Y ν ZA ZB c hY₁ hY₂ j).trans
    (sourceScale_le_tenth m ν ZA ZB hScale)
  have hδ := hPerturbation A B c Y e.val r (hLower₃.trans hr) e.property hc hNear hY₁ hY₂
  have hActual := (clusterOccupationThreshold_assignment_eq_fullProductGroundEnergy m Y ν σ).trans
    (congrArg₂ (fun Y₁ Y₂ => fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) hY₁ hY₂)
  have hShiftE : clusterCrossNormBound m n (r / 2) + |G - E| ≤ I * r⁻¹ :=
    (congrArg (fun x : ℝ => clusterCrossNormBound m n (r / 2) + |G - x| ≤ I * r⁻¹) hActual).mp hδ.2
  have hSmallE : clusterCrossNormBound m n (r / 2) + |G - E| ≤ g / 4 :=
    (congrArg (fun x : ℝ => clusterCrossNormBound m n (r / 2) + |G - x| ≤ g / 4) hActual).mp hδ.1
  have hNonneg : 0 ≤ clusterCrossNormBound m n (r / 2) := by unfold clusterCrossNormBound; positivity
  have hShift : |G - E| ≤ I * r⁻¹ := (le_add_of_nonneg_left hNonneg).trans hShiftE
  have hHi' := assignmentHighSchur_trueEnergy_of_sourcePackage m ν ZA ZB σ h₁ h₂ uA vB
    hC₁ hg hHighC (hPackage A B) c Y e.val r hScale hR e.property hc hY₁ hY₂ hδ.1 hδ.2
  have hAt := highBlockBundleC_at_configuration m Y ν hHighC σ c rfl hR hρ hY₁ hY₂
  dsimp only [HighBlockAtConfiguration] at hAt
  let lowModel (z : X) := assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e.val r z z
  have hMass := hLift A B c (hLower₄.trans hr) hGeo.2.2.2.2 hρ (hb₁c c) (hb₂c c)
  refine Exists.elim hAt fun _ hAt' => Exists.elim hAt' fun _ hAt'' =>
    Exists.elim (hCoords A B c) fun a ha => ?_
  have hBound := occupationAssignment_effectiveMin_on_product_coefficients m Y ν ZA ZB σ c e.val
    hScale e.property hc hY₁ hY₂ h₁.le h₂.le uA vB lowModel hg hHi' hne hAt''.2.2.1
    hSmallE hShift hMass.1 hMass.2
    (fun z hz p hp => by
      let cut := fullProductScaledGroundBallFormCutoff S (c false) (c true) (cutoffRadius_pos m ν ZA ZB hScale)
      change ‖fullDecoupledAtEnergyPair m₁ (Y₁ c) m₂ (Y₂ c) S E (cut p) (cut p)‖ ≤ D * r⁻¹ ^ 7
      have hBase : E = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
        simp only [E, Y₁, Y₂, ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_translate, fragmentGroundEnergy_rotate]
      rw [hBase]
      exact hDec A B c hrPos hGeo.2.2.2.2 (cutoffRadius_pos m ν ZA ZB hScale)
        uA vB z z p p huA hvB hz.le hz.le hp hp)
    (fun z hz => hCross A B Y c e.val hScale e.property hc hY₁ hY₂ z z hz.le hz.le) a ha (W c e) (hW c e)
  refine Exists.elim hBound fun U' hU' => ?_
  have hSame : U' = U c := fullDecoupledGroundComplement_weakInverse_unique m₁ (Y₁ c) m₂ (Y₂ c)
    S (hb₁c c) (hb₂c c) hg₀ (hGap A B (c false) (c true) (hb₁c c) (hb₂c c))
    U' (U c) (fun f w => hU'.1 f w.val) (fun f w => (hEnergy c).symm ▸ hU c f w.val)
  have h := hU'.2
  rw [hSame, hEnergy c] at h
  exact h

end Isomerization
