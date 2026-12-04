import Isomerization.BoundFragmentRotationTransport
import Isomerization.FullDecoupledGroundInverse

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- The same isolated product gap controls all independent rotations and
translations of two fixed strictly bound fragments. -/
theorem exists_boundDecoupledFragmentProductGap_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Z₁ S.card) (hb₂ : FragmentBindingCondition m₂ Z₂ (n - S.card)) :
    ∃ g > 0, ∀ (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial),
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ U₁ Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ U₂ Z₂)
      ∀ (h₁ : FragmentBindingCondition m₁ Y₁ S.card) (h₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
        BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S h₁ h₂ g := by
  obtain ⟨g₁, hg₁, hGap₁⟩ := exists_coulombGroundProjectionGapOfBinding_rigid_uniform m₁ Z₁ hb₁
  obtain ⟨g₂, hg₂, hGap₂⟩ := exists_coulombGroundProjectionGapOfBinding_rigid_uniform m₂ Z₂ hb₂
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, ?_⟩
  intro U₁ U₂ c₁ c₂
  dsimp only
  intro h₁ h₂
  exact boundDecoupledFragmentProductGap_of_fragment_gaps _ _ _ _ S h₁ h₂ hg₁.le hg₂.le
    (boundFragmentGroundBasisGap_of_projectionGap _ _ h₁ g₁ (hGap₁ U₁ c₁))
    (boundFragmentGroundBasisGap_of_projectionGap _ _ h₂ g₂ (hGap₂ U₂ c₂))

theorem fullProductGroundEnergy_rigid_motion
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) :
    fullProductGroundEnergy m₁ (translate m₁ c₁ (rotateConfiguration m₁ U₁ Z₁))
      m₂ (translate m₂ c₂ (rotateConfiguration m₂ U₂ Z₂)) S = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
  simp only [fullProductGroundEnergy, fragmentGroundEnergy_translate, fragmentGroundEnergy_rotate]

set_option maxHeartbeats 1300000 in
theorem exists_boundDecoupledFragmentProductGap_translate_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Z₁ S.card) (hb₂ : FragmentBindingCondition m₂ Z₂ (n - S.card)) :
    ∃ g > 0, ∀ (c₁ c₂ : Spatial)
      (h₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
      (h₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card)),
        BoundDecoupledFragmentProductGap m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S h₁ h₂ g := by
  obtain ⟨g₁, hg₁, hGap₁⟩ := exists_coulombGroundProjectionGapOfBinding_translation_uniform m₁ Z₁ hb₁
  obtain ⟨g₂, hg₂, hGap₂⟩ := exists_coulombGroundProjectionGapOfBinding_translation_uniform m₂ Z₂ hb₂
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun c₁ c₂ h₁ h₂ => ?_⟩
  exact boundDecoupledFragmentProductGap_of_fragment_gaps _ _ _ _ S h₁ h₂ hg₁.le hg₂.le
    (boundFragmentGroundBasisGap_of_projectionGap _ _ h₁ g₁ (hGap₁ c₁))
    (boundFragmentGroundBasisGap_of_projectionGap _ _ h₂ g₂ (hGap₂ c₂))

end Isomerization
