import Isomerization.NeutralDispersionBodyFrame

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

local notation "Direction" => {e : Spatial // ‖e‖ = 1}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7500000 in
/-- Rotating both fragments and the separation direction together preserves
the exact dispersion coefficient in the transported product coordinates. -/
theorem assignmentNeutralDispersion_commonRotation_from_identity
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    (D : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
      (Bool → Spatial) → Direction → PiLp 2 (fun _ : ι => ℂ) → ℂ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    (∀ A B, AssignmentNeutralDispersionModel m ν σ (rotateConfiguration m₁ A Z₁)
      (rotateConfiguration m₂ B Z₂) h₁ h₂ (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) (D A B)) →
    ∀ (A : Spatial ≃ₗᵢ[ℝ] Spatial) (e f : Direction), A e.val = f.val →
      ∀ (c c₀ : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)), D A A c f z = D 1 1 c₀ e z := by
  intro S m₁ m₂ hD A e f hAxis c c₀ z
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ h₂
  obtain ⟨_, _, U, hU, _, _⟩ := exists_fullDecoupledAmbientReducedInverse m₁ Z₁ m₂ Z₂ S hb₁ hb₂
  obtain ⟨W, hW, hPair⟩ :=
    AssignmentNeutralDispersionModel.exists_bodyFrame_source_pairing A A f (hD A A) U hU
  obtain ⟨W₀, hW₀, hPair₀⟩ :=
    AssignmentNeutralDispersionModel.exists_bodyFrame_source_pairing 1 1 e (hD 1 1) U hU
  have hSource : W z = W₀ z := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    filter_upwards [hW z s, hW₀ z s] with x hx hx₀
    rw [hx, hx₀, ← hAxis]
    simp only [bodyFrameRotatedDipoleSourceSpinor, dipoleDipoleCoefficient, LinearIsometryEquiv.coe_one,
      id_eq, LinearIsometryEquiv.inner_map_map]
  rw [hPair c z, hPair₀ c₀ z, hSource]

end Isomerization
