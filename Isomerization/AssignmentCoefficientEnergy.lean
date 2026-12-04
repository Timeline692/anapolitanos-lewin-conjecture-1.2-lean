import Isomerization.AssignmentCutoffEffectiveEnergy
import Isomerization.AssignmentHighCoercivity
import Isomerization.AssignmentHighTrueEnergy
import Isomerization.GroundDipoleModelCoherence

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

private theorem unitRayleighValues_isometryEquiv
    {X P : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (a : X ≃ₗᵢ[ℂ] P) (f : X → ℝ) :
    {v : ℝ | ∃ z : P, ‖z‖ = 1 ∧ v = f (a.symm z)} =
      {v : ℝ | ∃ z : X, ‖z‖ = 1 ∧ v = f z} := by
  ext v
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨a.symm z, (a.symm.norm_map z).trans hz, h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨a z, (a.norm_map z).trans hz, h.trans (congrArg f (a.symm_apply_apply z)).symm⟩

set_option maxHeartbeats 9000000 in
/-- Compare the true occupation energy with one finite-dimensional Rayleigh
model. The permanent interaction and the induced dipole term both use the
same reference coordinates and the same physical vectors as the Schur form. -/
theorem occupationAssignment_effectiveMin_on_product_coefficients
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (c : Bool → Spatial) (e : Spatial) {r : ℝ}
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) (he : ‖e‖ = 1) (hc : c true - c false = r • e)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (lowModel : PiLp 2 (fun _ : ι => ℂ) → ℂ) {B D L I M g : ℝ} (hg : 0 < g)
    (hHi : AssignmentHighSchurAtTrueEnergy m ν Z₁ Z₂ σ h₁ h₂ u v B c Y e r hr he hc hY₁ hY₂)
    (hne : (dirichletTrialEnergies m Y (clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ))).Nonempty) :
    let q := clusterAssignmentAllocation σ
    let S := electronicRegionIndices (some ∘ σ) false
    let X := PiLp 2 (fun _ : ι => ℂ)
    let H := FermionAmbientL2 n
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let Y₁ := translate m₁ (c false) Z₁
    let Y₂ := translate m₂ (c true) Z₂
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
    let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let G := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q)
    let cpos : Positions n := fun i => if i ∈ S then c false else c true
    let T := ambientScaledProductBallCutoff cpos (8 * (r / 10))
    let T₀ := T.comp K₀.subtypeL
    let K := LinearMap.range T₀.toLinearMap
    let Q := HighCellDomain S (r / 10) c σ (cutoffRangeProjection K₀ T)
    let J := HighCellEmbedding S (r / 10) c σ
    let B₀ := HighCellDecoupled m Y ν S (r / 10) c σ E
    let J₀ := fullProductAmbientEmbedding S
    let Q₀ := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P₀ := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let hd := half_pos_of_sourceScale_le m ν Z₁ Z₂ hr
    let hGeo := clusterAssignment_tenth_geometry c e (by linarith only [hd]) he hc
    let hNear := fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
      (sourceScale_le_tenth m ν Z₁ Z₂ hr)
    let V := ambientAssignmentCrossOperator m Y ν hd c q hGeo.2.2.1 hNear
    let ref (z : X) := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
    (∀ w : Q, (g / 2) * ‖J w.val‖ ^ 2 ≤ (B₀ w.val w.val).re) →
    clusterCrossNormBound m n (r / 2) + |G - E| ≤ g / 4 →
    |G - E| ≤ I * r⁻¹ →
    (∀ p : K₀, ‖p‖ = 1 → |‖T₀ p‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6) →
    (∃ lift : K →L[ℂ] fullProductDirichletFormDomain S (clusterAssignmentCell (r / 10) c σ),
      ∀ k : K, J (lift k) = k.val) →
    (∀ z : X, ‖z‖ = 1 → ∀ p : fullProductFormDomain S, J₀ p = ref z →
      let s := fullProductScaledGroundBallFormCutoff S (c false) (c true) (cutoffRadius_pos m ν Z₁ Z₂ hr) p
      ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E s s‖ ≤ D * r⁻¹ ^ 7) →
    (∀ z : X, ‖z‖ = 1 → ‖inner ℂ (T (ref z)) (V (T (ref z))) - lowModel z‖ ≤ L * r⁻¹ ^ 7) →
    ∀ (a : X ≃ₗᵢ[ℂ] K₀), (∀ z, (a z).val = ref z) →
    ∀ (W : X →L[ℂ] H), (∀ z s, (W z s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S cpos e (fragmentShapeDipole m ν false Z₁)
        (fragmentShapeDipole m ν true Z₂) Finset.univ (fun i => z i) u v s) →
      ∃ U₀ : H →L[ℂ] Q₀,
        (∀ t (w : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U₀ t).val =
          inner ℂ (J₀ w) (t - P₀ t)) ∧
        |G - E - sInf {t : ℝ | ∃ z : X, ‖z‖ = 1 ∧
          t = (lowModel z - (r⁻¹ ^ 6 : ℝ) • inner ℂ (W z) (J₀ (U₀ (W z)).val)).re}| ≤
          (D + L + I * M + B) * r⁻¹ ^ 7 := by
  dsimp only [AssignmentHighSchurAtTrueEnergy] at hHi
  dsimp only
  intro hGap hSmall hShift hMass hLift hDec hCross a ha W hW
  let S := electronicRegionIndices (some ∘ σ) false
  let q := clusterAssignmentAllocation σ
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let hd := half_pos_of_sourceScale_le m ν Z₁ Z₂ hr
  let hGeo := clusterAssignment_tenth_geometry c e (by linarith only [hd]) he hc
  let hNear := fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
    (sourceScale_le_tenth m ν Z₁ Z₂ hr)
  let R := 8 * (r / 10)
  let ρ := r / 10
  let hR := cutoffRadius_pos m ν Z₁ Z₂ hr
  have hRρ : R / 8 ≤ ρ := by dsimp only [R, ρ]; linarith
  let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
  let T₀ := T.comp K₀.subtypeL
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let G := closedDirichletGroundEnergy m Y (clusterOccupationSector ρ c q)
  let B₀ := HighCellDecoupled m Y ν S ρ c σ E
  let J₀ := fullProductAmbientEmbedding S
  let V := ambientAssignmentCrossOperator m Y ν hd c q hGeo.2.2.1 hNear
  have hCoerc := occupationAssignmentCutoffComplement_coercive m Y ν hGeo.1 hd c q
    hGeo.2.2.1 hGeo.2.2.2.1 hNear σ rfl S rfl K₀ T E G hg hSmall hGap
  have hDecForm := highCellDecoupled_eq_translated m Y ν Z₁ Z₂ c hY₁ hY₂ S ρ σ E
  have hFullForm : fullDecoupledAtEnergyPair m₁ (nuclearFragmentConfiguration m Y ν false)
      m₂ (nuclearFragmentConfiguration m Y ν true) S E = fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E :=
    congrArg₂ (fun A B => fullDecoupledAtEnergyPair m₁ A m₂ B S E) hY₁ hY₂
  refine Exists.elim hLift fun lift hL => Exists.elim hHi fun U₀ hU₀ => ?_
  refine Exists.elim hU₀ fun U hU => ⟨U₀, hU.1, ?_⟩
  let correction z := (r⁻¹ ^ 6 : ℝ) • inner ℂ (W z) (J₀ (U₀ (W z)).val)
  let model z := (lowModel z - correction z).re
  have hValues := unitRayleighValues_isometryEquiv a model
  refine (congrArg (fun s : Set ℝ => |G - E - sInf s| ≤ (D + L + I * M + B) * r⁻¹ ^ 7) hValues).mp ?_
  refine occupationAssignment_groundEnergy_sub_effectiveMin_le m Y ν hGeo.1 hd hR hRρ
    c q hGeo.2.2.1 hGeo.2.2.2.1 hNear σ rfl S rfl hne K₀ E (lowModel ∘ a.symm)
    (correction ∘ a.symm) hCoerc.1 hShift hMass hCoerc.2 lift hL ?_ U hU.2.1 ?_
  · intro x hx
    let z := a.symm x
    have hz : ‖z‖ = 1 := (a.symm.norm_map x).trans hx
    have hPhys := (congrArg Subtype.val (a.apply_symm_apply x)).symm.trans (ha z)
    refine Exists.elim (hU.2.2 z hz) fun p hp => Exists.elim hp fun _ hb => Exists.elim hb fun _ hw => ?_
    have hLiftVal := fullProductDirichletLift_cutoffRangeMap_val c σ S (ρ := ρ) hR K₀ x p
      (hw.1.trans hPhys.symm) lift hL
    let k := cutoffRangeMap T₀ x
    have hD : ‖B₀ (lift k) (lift k)‖ ≤ D * r⁻¹ ^ 7 := by
      let s := fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p
      have hv : (lift k).val = s := hLiftVal
      have hPair := congrArg (fun F : _ →L⋆[ℂ] _ →L[ℂ] ℂ => F (lift k) (lift k)) hDecForm
      have hCut := congrArg₂ (fun x y : fullProductFormDomain S => fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E x y)
        hv hv
      exact (congrArg (fun a : ℂ => ‖a‖ ≤ D * r⁻¹ ^ 7) (hPair.trans hCut)).mpr (hDec z hz p hw.1)
    have hX := hCross z hz
    have hTx := congrArg T hPhys
    change ‖B₀ (lift k) (lift k) + inner ℂ (T x.val) (V (T x.val)) - lowModel z‖ ≤ _
    rw [hTx, add_sub_assoc]
    exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add hD hX)
  · intro x hx
    let z := a.symm x
    have hz : ‖z‖ = 1 := (a.symm.norm_map x).trans hx
    have hPhys := (congrArg Subtype.val (a.apply_symm_apply x)).symm.trans (ha z)
    refine Exists.elim (hU.2.2 z hz) fun p hp => Exists.elim hp fun b hb => Exists.elim hb fun w hw => ?_
    have hwW := fermionAmbientL2_eq_of_same_spinor_ae hw.2.2.1 (hW z)
    refine ⟨p, b, hw.1.trans hPhys.symm, ?_, ?_⟩
    · intro w'
      rw [hFullForm]
      exact hw.2.1 w'
    · change ‖_ - correction z‖ ≤ _
      rw [show T₀ x = T x.val from rfl, congrArg T hPhys]
      have h := hw.2.2.2
      rw [hwW] at h
      exact h

end Isomerization
