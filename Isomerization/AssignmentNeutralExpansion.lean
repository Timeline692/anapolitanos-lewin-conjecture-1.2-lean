import Isomerization.AssignmentCoefficientEnergy
import Isomerization.AssignmentCutoffLowSpace
import Isomerization.AssignmentGroundDecoupledCutoff
import Isomerization.AssignmentMultipoleEnergy
import Isomerization.ClusterOccupationSelection
import Isomerization.GroundDipoleLinearSource

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

/-- The physical dipole source attached to each vector of the reference basis. -/
def AssignmentReferenceDipoleSource {n : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin n)) (c : Positions n) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n) : Prop :=
  ∀ (z : PiLp 2 (fun _ : ι => ℂ)) (s : Spins n),
    (W z s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S c e d₁ d₂
      Finset.univ (fun i => z i) u v s

/-- The physical inverse of the isolated decoupled form on its ground-space complement. -/
def AssignmentReferenceWeakInverse {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) (E₀ : ℝ)
    (U : FermionAmbientL2 n →L[ℂ] fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂) : Prop :=
  ∀ f (w : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E₀ w (U f).val =
    inner ℂ (fullProductAmbientEmbedding S w) (f - fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ f)

/-- The coefficient of order six coming from the reduced inverse of the
isolated product, expressed at the two centers. -/
def AssignmentNeutralDispersionModel {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (dispersion : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ) : Prop :=
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let X := PiLp 2 (fun _ : ι => ℂ)
  let Y₁ (c : Bool → Spatial) := translate m₁ (c false) Z₁
  let Y₂ (c : Bool → Spatial) := translate m₂ (c true) Z₂
  let hb₁c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₁ (Y₁ c) h₁
  let hb₂c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₂ (Y₂ c) h₂
  let H := FermionAmbientL2 n
  let Q (c : Bool → Spatial) := fullProductGroundComplementFormDomain m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c)
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  ∀ (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}),
    ∃ (W : X →L[ℂ] H) (U : H →L[ℂ] Q c),
      AssignmentReferenceDipoleSource S (fun i => if i ∈ S then c false else c true) e.val
        (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v W ∧
      AssignmentReferenceWeakInverse m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c) E₀ U ∧
      ∀ z : X, dispersion c e z = inner ℂ (W z) (fullProductAmbientEmbedding S (U (W z)).val)

/-- The order-seven error estimate, with energy measured either in the
occupation sector or in the full molecule. -/
def AssignmentNeutralExpansionBound {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (dispersion : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ)
    (energy : Configuration m → (Bool → Spatial) → ℝ → ℝ) (C r₀ : ℝ) : Prop :=
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let X := PiLp 2 (fun _ : ι => ℂ)
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  0 ≤ C ∧ 1 ≤ r₀ ∧ ∀ (Y : Configuration m) (c : Bool → Spatial)
    (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ), r₀ ≤ r → c true - c false = r • e.val →
    nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) Z₁ →
    nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) Z₂ →
    |energy Y c r - E₀ - sInf {t : ℝ | ∃ z : X, ‖z‖ = 1 ∧ t =
      (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e.val r z z -
        (r⁻¹ ^ 6 : ℝ) • dispersion c e z).re}| ≤ C * r⁻¹ ^ 7

set_option maxHeartbeats 14000000 in
/-- With the two oriented fragment shapes fixed, the neutral occupation
energy has a sixth-order Rayleigh expansion. The full weak inverse and the
physical dipole source are chosen before the separation. -/
theorem exists_assignmentNeutral_sixthOrder_expansion {n : ℕ} {ι : Type*} [Fintype ι]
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
    (hCoords : ∀ (c : Bool → Spatial),
      let S := electronicRegionIndices (some ∘ σ) false
      let Y₁ := translate (nuclearFragment m ν false) (c false) Z₁
      let Y₂ := translate (nuclearFragment m ν true) (c true) Z₂
      let hb₁ := fragmentBindingCondition_of_le_charge (nuclearFragment m ν false) Y₁ h₁.le
      let hb₂ := fragmentBindingCondition_of_le_charge (nuclearFragment m ν true) Y₂ h₂.le
      ∃ a : PiLp 2 (fun _ : ι => ℂ) ≃ₗᵢ[ℂ]
          fullProductAmbientGroundSpan (nuclearFragment m ν false) Y₁ (nuclearFragment m ν true) Y₂ S hb₁ hb₂,
        ∀ z, (a z).val = assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v) :
    ∃ dispersion, AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁.le h₂.le u v dispersion ∧
      ∃ C r₀ : ℝ, AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v dispersion
        (fun Y c r => closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c
          (clusterAssignmentAllocation σ))) C r₀ := by
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let X := PiLp 2 (fun _ : ι => ℂ)
  let Y₁ (c : Bool → Spatial) := translate m₁ (c false) Z₁
  let Y₂ (c : Bool → Spatial) := translate m₂ (c true) Z₂
  let hb₁c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₁ (Y₁ c) h₁.le
  let hb₂c (c : Bool → Spatial) := fragmentBindingCondition_of_le_charge m₂ (Y₂ c) h₂.le
  let H := FermionAmbientL2 n
  let Q (c : Bool → Spatial) := fullProductGroundComplementFormDomain m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c)
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let Directions := {e : Spatial // ‖e‖ = 1}
  let d₁ := fragmentShapeDipole m ν false Z₁
  let d₂ := fragmentShapeDipole m ν true Z₂
  obtain ⟨A, M, g, C₀, D₀, L₀, cal⟩ :=
    exists_translatedDipoleCalibration m₁ Z₁ m₂ Z₂ S hn₁ hn₂ h₁.le h₂.le d₁ d₂ u v hu hv
  obtain ⟨C₁, hC₁, R₁, _, _, hHigh⟩ :=
    exists_highBlockBundle_of_calibration m₁ Z₁ m₂ Z₂ S h₁.le h₂.le d₁ d₂ u v cal
  have hHighC := highBlockBundleC_of_bundle hHigh
  obtain ⟨I, rShift, hI, hPerturbation⟩ :=
    exists_assignmentHighEnergyPerturbation m ν σ Z₁ Z₂ hn₁ hn₂ h₁.le h₂.le cal.gap_pos
  obtain ⟨B, hB, hHi⟩ := exists_assignmentHighSchur_trueEnergy_of_perturbation m ν Z₁ Z₂ σ hn₁ hn₂ h₁ h₂
    u v hu hv hC₁ cal.M_nonneg cal.gap_pos hI hHighC
  obtain ⟨M₁, rMass, hM₁, hrMass, hLift⟩ :=
    exists_assignmentCutoffLift_gram_control m₁ Z₁ m₂ Z₂ σ S rfl hn₁ hn₂ h₁.le h₂.le (4 / 5) (by norm_num)
  obtain ⟨D, hD, hDec⟩ := exists_assignmentGroundProductSum_decoupled_cutoff_le_inv_seventh σ
    m₁ Z₁ m₂ Z₂ u v hn₁ hn₂ h₁.le h₂.le hu hv (4 / 5) (by norm_num)
  obtain ⟨L, hL, hCross⟩ := exists_assignmentNeutral_physical_cross_sub_multipoleForm m ν Z₁ Z₂ σ
    u v hn₁ hn₂ h₁ h₂ hu hv
  obtain ⟨_, M₂, _, hM₂, hSource⟩ := exists_uniform_groundDipoleSource_scaledCutoff_invRadius
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ h₁.le h₂.le d₁ d₂ u v hu hv
  have hW (c : Bool → Spatial) (e : Directions) : ∃ W : X →L[ℂ] H,
      AssignmentReferenceDipoleSource S (fun i => if i ∈ S then c false else c true) e.val d₁ d₂ u v W := by
    let cpos : Positions n := fun i => if i ∈ S then c false else c true
    choose f hf hNorm _ using hSource cpos e.val e.property.le
    obtain ⟨W, hEq, _⟩ := exists_groundDipoleSourceContinuousLinearMap S cpos e.val d₁ d₂ u v f hf hM₂ hNorm
    exact ⟨W, fun z s => (hEq z).symm ▸ hf z s⟩
  choose W hW using hW
  have hEnergy (c : Bool → Spatial) : fullProductGroundEnergy m₁ (Y₁ c) m₂ (Y₂ c) S = E₀ := by
    simp only [E₀, fullProductGroundEnergy, Y₁, Y₂, fragmentGroundEnergy_translate]
  have hU (c : Bool → Spatial) : ∃ U : H →L[ℂ] Q c,
      AssignmentReferenceWeakInverse m₁ (Y₁ c) m₂ (Y₂ c) S (hb₁c c) (hb₂c c) E₀ U := by
    obtain ⟨U, hEq, _⟩ := exists_fullDecoupledAmbientReducedInverse_of_gap m₁ (Y₁ c) m₂ (Y₂ c)
      S (hb₁c c) (hb₂c c) cal.gap_pos (cal.gap (c false) (c true) (hb₁c c) (hb₂c c))
    exact ⟨U, (hEnergy c) ▸ hEq⟩
  choose U hU using hU
  let dispersion (c : Bool → Spatial) (e : Directions) (z : X) :=
    inner ℂ (W c e z) (fullProductAmbientEmbedding S (U c (W c e z)).val)
  let Z : ∀ a, Configuration (nuclearFragment m ν a) := fun a => by
    cases a
    · exact Z₁
    · exact Z₂
  obtain ⟨Rne, _, hNe⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact m ν n
    (K := {Z}) isCompact_singleton zero_lt_one
  let r₀ := max (10 * sourceScale m ν Z₁ Z₂) (max ((5 / 4) * R₁) (max rShift (max rMass (10 * Rne))))
  have hLower₁ : 10 * sourceScale m ν Z₁ Z₂ ≤ r₀ := le_max_left _ _
  have hLower₂ : (5 / 4) * R₁ ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hLower₃ : rShift ≤ r₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hLower₄ : rMass ≤ r₀ := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hLower₅ : 10 * Rne ≤ r₀ := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨dispersion, fun c e => ⟨W c e, U c, hW c e, hU c, fun _ => rfl⟩,
    D + L + I * M₁ + B, r₀, by positivity, hrMass.trans hLower₄, ?_⟩
  intro Y c e r hr hc hY₁ hY₂
  have hScale := hLower₁.trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hrMass.trans (hLower₄.trans hr))
  let hGeo := clusterAssignment_tenth_geometry c e.val hrPos e.property hc
  have hR : R₁ ≤ 8 * (r / 10) := by linarith only [hLower₂.trans hr]
  have hρ : (8 * (r / 10)) / 8 ≤ r / 10 := by linarith
  have hY (a : Bool) : nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Z a) := by
    cases a
    · exact hY₁
    · exact hY₂
  let q := clusterAssignmentAllocation σ
  let E := fullProductGroundEnergy m₁ (Y₁ c) m₂ (Y₂ c) S
  let G := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q)
  have hne := (hNe Z (Set.mem_singleton Z) Y c hY (r / 10) (by linarith only [hLower₅.trans hr]) hGeo.2.2.2.1 q).1
  have hNear j := (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
    (sourceScale_le_tenth m ν Z₁ Z₂ hScale)
  have hδ := hPerturbation c Y e.val r (hLower₃.trans hr) e.property hc hNear hY₁ hY₂
  have hActual := (clusterOccupationThreshold_assignment_eq_fullProductGroundEnergy m Y ν σ).trans
    (congrArg₂ (fun Y₁ Y₂ => fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) hY₁ hY₂)
  have hShiftE : clusterCrossNormBound m n (r / 2) + |G - E| ≤ I * r⁻¹ :=
    (congrArg (fun x : ℝ => clusterCrossNormBound m n (r / 2) + |G - x| ≤ I * r⁻¹) hActual).mp hδ.2
  have hSmallE : clusterCrossNormBound m n (r / 2) + |G - E| ≤ g / 4 :=
    (congrArg (fun x : ℝ => clusterCrossNormBound m n (r / 2) + |G - x| ≤ g / 4) hActual).mp hδ.1
  have hNonneg : 0 ≤ clusterCrossNormBound m n (r / 2) := by unfold clusterCrossNormBound; positivity
  have hShift : |G - E| ≤ I * r⁻¹ := (le_add_of_nonneg_left hNonneg).trans hShiftE
  have hHi' := hHi c Y e.val r hScale hR e.property hc hY₁ hY₂ hδ.1 hδ.2
  have hAt := highBlockBundleC_at_configuration m Y ν hHighC σ c rfl hR hρ hY₁ hY₂
  dsimp only [HighBlockAtConfiguration] at hAt
  let lowModel (z : X) := assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e.val r z z
  have hMass := hLift c (hLower₄.trans hr) hGeo.2.2.2.2 hρ (hb₁c c) (hb₂c c)
  refine Exists.elim hAt fun _ hAt' => Exists.elim hAt' fun _ hAt'' =>
    Exists.elim (hCoords c) fun a ha => ?_
  have hBound := occupationAssignment_effectiveMin_on_product_coefficients m Y ν Z₁ Z₂ σ c e.val
    hScale e.property hc hY₁ hY₂ h₁.le h₂.le u v lowModel cal.gap_pos hHi' hne hAt''.2.2.1
    hSmallE hShift hMass.1 hMass.2
    (fun z hz p hp => hDec c hrPos hGeo.2.2.2.2 (cutoffRadius_pos m ν Z₁ Z₂ hScale) z z hz.le hz.le p p hp hp)
    (fun z hz => hCross Y c e.val hScale e.property hc hY₁ hY₂ z z hz.le hz.le) a ha (W c e) (hW c e)
  refine Exists.elim hBound fun U' hU' => ?_
  have hSame : U' = U c := fullDecoupledGroundComplement_weakInverse_unique m₁ (Y₁ c) m₂ (Y₂ c)
    S (hb₁c c) (hb₂c c) cal.gap_pos (cal.gap (c false) (c true) (hb₁c c) (hb₂c c))
    U' (U c) (fun f w => hU'.1 f w.val) (fun f w => (hEnergy c).symm ▸ hU c f w.val)
  have h := hU'.2
  rw [hSame, hEnergy c] at h
  exact h

end Isomerization
