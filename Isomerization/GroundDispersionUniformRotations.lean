import Isomerization.GroundDipoleBodyTensorField
import Isomerization.NeutralGroundDispersionPositive
import Isomerization.SpatialSO3Compact

open Set Metric

noncomputable section
namespace Isomerization

private abbrev DispersionDirections := {e : Spatial // ‖e‖ = 1}

private theorem compactSpace_dispersionDirections : CompactSpace DispersionDirections := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {e : Spatial | ‖e‖ = 1}
  have h : {e : Spatial | ‖e‖ = 1} = sphere (0 : Spatial) 1 := by
    ext e
    simp only [mem_setOf_eq, mem_sphere, dist_zero_right]
  rw [h]
  exact isCompact_sphere _ _

set_option maxHeartbeats 4000000 in
/-- The genuine dispersion has one positive lower bound for fixed internal
shapes, covering independent rotations, unit separation directions,
normalized product ground states, and all placements. -/
theorem exists_uniform_positive_assignmentDispersion_rotations
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    (D : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
      (Bool → Spatial) → DispersionDirections → PiLp 2 (fun _ : ι => ℂ) → ℂ)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    (∀ A B, AssignmentNeutralDispersionModel m ν σ (rotateConfiguration m₁ A Z₁)
      (rotateConfiguration m₂ B Z₂) h₁ h₂ (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) (D A B)) →
    (∀ A B, AssignmentZeroCentreGroundCoordinates m ν σ (rotateConfiguration m₁ A Z₁)
      (rotateConfiguration m₂ B Z₂) h₁ h₂ (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i))) →
    ∃ b : ℝ, 0 < b ∧ ∀ c (A B : SpatialSO3) e z, ‖z‖ = 1 →
      b ≤ (D (SpatialSO3.toIsometry A) (SpatialSO3.toIsometry B) c e z).re := by
  intro S m₁ m₂ hD hCoords
  let V := PiLp 2 (fun _ : ι => ℂ)
  by_cases hUnit : ∃ z : V, ‖z‖ = 1
  · obtain ⟨z₀, hz₀⟩ := hUnit
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ h₂
    obtain ⟨_, _, U, hU, _, _⟩ := exists_fullDecoupledAmbientReducedInverse m₁ Z₁ m₂ Z₂ S hb₁ hb₂
    obtain ⟨F, hContinuousF, hF⟩ := @exists_continuous_assignmentDispersion_bodyTensor
      n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD U hU
    letI : CompactSpace DispersionDirections := compactSpace_dispersionDirections
    let X := SpatialSO3 × SpatialSO3 × DispersionDirections × V
    let K : Set X := univ ×ˢ (univ ×ˢ (univ ×ˢ sphere (0 : V) 1))
    have hK : IsCompact K :=
      isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_sphere _ _)))
    let e₀ : DispersionDirections := ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0⟩
    have hNonempty : K.Nonempty :=
      ⟨(1, 1, e₀, z₀), mem_univ _, mem_univ _, mem_univ _, mem_sphere_zero_iff_norm.mpr hz₀⟩
    have hPos (p : X) (hp : p ∈ K) : 0 < (F p).re := by
      obtain ⟨A, B, e, z⟩ := p
      have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.2.2
      have hzNe : z ≠ 0 := by
        intro h
        rw [h, norm_zero] at hz
        exact zero_ne_one hz
      let A' := SpatialSO3.toIsometry A
      let B' := SpatialSO3.toIsometry B
      rw [hF (fun _ => 0) A B e z]
      exact @AssignmentNeutralDispersionModel.pos_of_nonzero n ι _ m ν σ
        (rotateConfiguration m₁ A' Z₁) (rotateConfiguration m₂ B' Z₂) h₁ h₂ _ _ (D A' B')
        (hD A' B') (hCoords A' B') hn₁ hn₂ (fun _ => 0) e z hzNe
    obtain ⟨b, hb, hLower⟩ := Spectral.positive_lower_bound_on_compact hK hNonempty
      (Complex.continuous_re.comp hContinuousF).continuousOn hPos
    refine ⟨b, hb, fun c A B e z hz => ?_⟩
    rw [← hF c A B e z]
    exact hLower (A, B, e, z) ⟨mem_univ _, mem_univ _, mem_univ _, mem_sphere_zero_iff_norm.mpr hz⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ _ z hz => (hUnit ⟨z, hz⟩).elim⟩

end Isomerization
