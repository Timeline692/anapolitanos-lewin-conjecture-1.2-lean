import Isomerization.DecoupledDipoleRotation
import Isomerization.NeutralDispersionCenterIndependence
import Isomerization.AssignmentSourceRotation

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

private theorem translateAmbientSpinor_product_zero {n : ℕ} (S : Finset (Fin n))
    (f : FermionAmbientL2 n) : translateAmbientSpinor (productTranslationVector S 0 0) f = f := by
  have hVector : productTranslationVector S (0 : Spatial) 0 = 0 := by
    funext i
    simp [productTranslationVector]
  rw [hVector]
  apply PiLp.ext
  intro s
  apply Lp.ext
  simpa only [sub_zero] using translateAmbientSpinor_ae (0 : Positions n) f s

set_option maxHeartbeats 6500000 in
/-- In the physical dispersion of independently rotated fragments, the
source can be expressed in the unrotated fragment coordinates and paired
with a single fixed reduced inverse, for every placement and direction. -/
theorem AssignmentNeutralDispersionModel.exists_bodyFrame_source_pairing
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1}) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ h₂
    let S₀ := fullProductGroundComplementFormDomain m₁ Z₁ m₂ Z₂ S hb₁ hb₂
    let ZA := rotateConfiguration m₁ A Z₁
    let ZB := rotateConfiguration m₂ B Z₂
    let uA (i : ι) := rotateClosedForm S.card A (u i)
    let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
    AssignmentNeutralDispersionModel m ν σ ZA ZB h₁ h₂ uA vB D →
    ∀ U : FermionAmbientL2 n →L[ℂ] S₀,
      AssignmentReferenceWeakInverse m₁ Z₁ m₂ Z₂ S hb₁ hb₂ (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S) U →
      ∃ W : PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n,
        (∀ z s, (W z s : Positions n → ℂ) =ᵐ[volume] bodyFrameRotatedDipoleSourceSpinor S A B e.val
          (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v (fun i => z i) s) ∧
        ∀ c z, D c e z = inner ℂ (W z) (fullProductAmbientEmbedding S (U (W z)).val) := by
  intro S m₁ m₂ hb₁ hb₂ S₀ ZA ZB uA vB hD U hU
  let hk₁ := fragmentBindingCondition_of_le_charge m₁ ZA h₁
  let hk₂ := fragmentBindingCondition_of_le_charge m₂ ZB h₂
  let X := PiLp 2 (fun _ : ι => ℂ)
  let H := FermionAmbientL2 n
  let T := rotateProductAmbientSpinor S A B
  let d₁ := fragmentShapeDipole m ν false Z₁
  let d₂ := fragmentShapeDipole m ν true Z₂
  have hZA : fragmentShapeDipole m ν false ZA = A d₁ := fragmentShapeDipole_rotate m ν false Z₁ A
  have hZB : fragmentShapeDipole m ν true ZB = B d₂ := fragmentShapeDipole_rotate m ν true Z₂ B
  obtain ⟨W', U₀, hW₀, hU₀, hPair⟩ := hD (fun _ => 0) e
  have hW' : AssignmentReferenceDipoleSource S 0 e.val (A d₁) (B d₂) uA vB W' := by
    intro z s
    simpa only [ite_self, hZA, hZB] using hW₀ z s
  let W : X →L[ℂ] H := T.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp W'
  have hTransport (z : X) : T (W z) = W' z := T.apply_symm_apply (W' z)
  have hSpinor (z : X) (s : Spins n) :
      (W z s : Positions n → ℂ) =ᵐ[volume] bodyFrameRotatedDipoleSourceSpinor S A B e.val d₁ d₂
        u v (fun i => z i) s := by
    obtain ⟨w, hw, hTw⟩ := exists_bodyFrameRotatedDipoleSource_of_rotated S A B e.val d₁ d₂
      u v (fun i => z i) (W' z) (hW' z)
    have hEq : W z = w := T.injective ((hTransport z).trans hTw.symm)
    rw [hEq]
    exact hw s
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Z₁ m₂ Z₂ S hb₁ hb₂
  obtain ⟨g', hg', hGap'⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ ZA m₂ ZB S hk₁ hk₂
  obtain ⟨U', hU', _, _⟩ := exists_fullDecoupledAmbientReducedInverse_of_gap
    m₁ ZA m₂ ZB S hk₁ hk₂ hg' hGap'
  let YA := translate m₁ 0 ZA
  let YB := translate m₂ 0 ZB
  let ha := fragmentBindingCondition_of_le_charge m₁ YA h₁
  let hb := fragmentBindingCondition_of_le_charge m₂ YB h₂
  have hEnergy : fullProductGroundEnergy m₁ YA m₂ YB S = fullProductGroundEnergy m₁ ZA m₂ ZB S := by
    simp only [YA, YB, fullProductGroundEnergy, fragmentGroundEnergy_translate]
  obtain ⟨g₀, hg₀, hGap₀⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect
    m₁ YA m₂ YB S ha hb
  have hWeak₀ (f : H) (w : fullProductFormDomain S) :
      fullDecoupledAtEnergyPair m₁ YA m₂ YB S (fullProductGroundEnergy m₁ YA m₂ YB S) w (U₀ f).val =
        inner ℂ (fullProductAmbientEmbedding S w) (f - fullProductAmbientGroundProjection m₁ YA m₂ YB S ha hb f) := by
    rw [hEnergy]
    exact hU₀ f w
  have hTranslate := (fullDecoupledWeakInverse_translate m₁ ZA m₂ ZB S 0 0 hk₁ hk₂ ha hb hg' hg₀
    hGap' hGap₀ U' U₀ (fun t w => hU' t w.val) (fun t w => hWeak₀ t w.val)).2
  have hInv := (fullDecoupledWeakInverse_rotate m₁ Z₁ m₂ Z₂ S A B hb₁ hb₂ hk₁ hk₂
    hg hg' hGap hGap' U U' (fun t w => hU t w.val) (fun t w => hU' t w.val)).2
  refine ⟨W, hSpinor, fun c z => ?_⟩
  rw [hD.eq_at_zero_centers c e z, hPair z]
  have hT := hTranslate (W' z) (W' z)
  rw [translateAmbientSpinor_product_zero S] at hT
  have hI := hInv (W z) (W z)
  change inner ℂ (T (W z)) (fullProductAmbientEmbedding S (U' (T (W z))).val) = _ at hI
  rw [hTransport] at hI
  exact hT.trans hI

end Isomerization
