import Isomerization.BoundFragmentRotationTransport
import Isomerization.OccupationProductGap

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1000000 in
/-- The same positive closed occupation product gap works for all independent
rigid motions of two fixed strictly bound fragments. -/
theorem exists_closedBoundOccupationProductGap_rigid_uniform {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (Q false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (Q true) (n - S.card)) :
    ∃ g > 0, ∀ (Y : Configuration m) (U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial) (c₀ : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c₀ a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
      ∃ (hb₁Y : FragmentBindingCondition (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) S.card)
        (hb₂Y : FragmentBindingCondition (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) (n - S.card)),
        ClosedBoundOccupationProductGapAt m Y ν σ S hb₁Y hb₂Y g := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  obtain ⟨g₁, hg₁, hLeft⟩ := exists_coulombGroundProjectionGapOfBinding_rigid_uniform m₁ (Q false) hb₁
  obtain ⟨g₂, hg₂, hRight⟩ := exists_coulombGroundProjectionGapOfBinding_rigid_uniform m₂ (Q true) hb₂
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun Y U c₀ hY => ?_⟩
  have h₁ : ∃ hb₁Y : FragmentBindingCondition m₁ (nuclearFragmentConfiguration m Y ν false) S.card,
      BoundFragmentGroundBasisGap m₁ (nuclearFragmentConfiguration m Y ν false) hb₁Y g₁ := by
    rw [hY false]
    let Z := rotateConfiguration m₁ (U false) (Q false)
    let hZ := fragmentBinding_rotate m₁ (Q false) (U false) hb₁
    let hb₁Y := fragmentBinding_translate m₁ Z (c₀ false) hZ
    exact ⟨hb₁Y, boundFragmentGroundBasisGap_of_projectionGap m₁ _ hb₁Y g₁ (hLeft (U false) (c₀ false))⟩
  have h₂ : ∃ hb₂Y : FragmentBindingCondition m₂ (nuclearFragmentConfiguration m Y ν true) (n - S.card),
      BoundFragmentGroundBasisGap m₂ (nuclearFragmentConfiguration m Y ν true) hb₂Y g₂ := by
    rw [hY true]
    let Z := rotateConfiguration m₂ (U true) (Q true)
    let hZ := fragmentBinding_rotate m₂ (Q true) (U true) hb₂
    let hb₂Y := fragmentBinding_translate m₂ Z (c₀ true) hZ
    exact ⟨hb₂Y, boundFragmentGroundBasisGap_of_projectionGap m₂ _ hb₂Y g₂ (hRight (U true) (c₀ true))⟩
  obtain ⟨hb₁Y, h₁⟩ := h₁
  obtain ⟨hb₂Y, h₂⟩ := h₂
  exact ⟨hb₁Y, hb₂Y, closedBoundOccupationProductGap_of_decoupledProductGap m Y ν σ S hS hb₁Y hb₂Y _
    (boundDecoupledFragmentProductGap_of_fragment_gaps m₁ (nuclearFragmentConfiguration m Y ν false)
      m₂ (nuclearFragmentConfiguration m Y ν true) S hb₁Y hb₂Y hg₁.le hg₂.le h₁ h₂)⟩

end Isomerization
