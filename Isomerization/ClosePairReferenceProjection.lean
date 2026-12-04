import Isomerization.ProductCutoffProjection
import Isomerization.OccupationProductComplement

open Set
open scoped BigOperators InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- A strict pair trial at fixed body shapes has a physical product
representative near the isolated product ground space. The squared
projection defect is bounded by the cross-potential norm over the
isolated product gap. -/
theorem exists_closePair_groundProjection_defect_le {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (σ : Fin n → Bool)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    let q := clusterAssignmentAllocation σ
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let E₀ := fragmentGroundEnergy m₁ (Q false) S.card + fragmentGroundEnergy m₂ (Q true) (n - S.card)
    ∃ g > 0, ∀ (Y : Configuration m) (c : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      ∀ (R d : ℝ), 0 < R → 0 < d →
      (Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) →
      (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ R) →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
        closedMass u = 1 → closedFragmentEnergyForm m Y n u ≤ E₀ →
        let a := coulombGroundBasisJointOfBinding m₁ (nuclearFragmentConfiguration m Y ν false)
          (fragmentBindingCondition_of_le_charge _ _ h₁)
        let b := coulombGroundBasisJointOfBinding m₂ (nuclearFragmentConfiguration m Y ν true)
          (fragmentBindingCondition_of_le_charge _ _ h₂)
        let w := occupationRepresentativeProductMap R c q σ S u
        ‖w - l2ProductTensorProjection a b w‖ ^ 2 ≤ clusterCrossNormBound m n d / g := by
  intro S q m₁ m₂ E₀
  obtain ⟨g, hg, hGap⟩ :=
    exists_closedOccupationProductGap_translation_uniform m ν σ S rfl h₁ h₂ Q
  refine ⟨g, hg, ?_⟩
  intro Y c hShape R d hR hd hSep hFour hY u hu hMass hEnergy a b w
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  let B := closedOccupationDecoupledPair m Y ν hd c q hSep hY (nuclearRepulsion m Y - 1)
  have hWeight : ‖w - l2ProductTensorProjection a b w‖ ^ 2 =
      closedMass u - twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ w := by
    rw [l2ProductTensorProjection_sub_norm_sq_eq a b
      (coulombGroundBasisJointOfBinding_orthonormal m₁ Y₁ hb₁)
      (coulombGroundBasisJointOfBinding_orthonormal m₂ Y₂ hb₂)]
    rw [show ‖w‖ ^ 2 = closedMass u from occupationRepresentativeProductMap_norm_sq hR hFour q σ rfl S hu]
    rfl
  have hDefect : g * (closedMass u - twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ w) ≤
      (B u u).re -
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) * closedMass u :=
    hGap Y c hShape hR hd c q rfl hSep hFour hY u hu
  have hShift : fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card) = E₀ := by
    simp only [Y₁, Y₂, E₀, m₁, m₂, hShape, fragmentGroundEnergy_translate]
  have hCross : -(clusterCrossNormBound m n d * closedMass u) ≤
      closedFragmentEnergyForm m Y n u - (B u u).re :=
    (abs_le.mp (abs_closedOccupationInteracting_sub_decoupled_le_mass
      m Y ν hd c q hSep hY (nuclearRepulsion m Y - 1) u)).1
  rw [← hWeight, hShift, hMass, mul_one] at hDefect
  rw [hMass, mul_one] at hCross
  apply (le_div_iff₀ hg).mpr
  linarith only [hDefect, hEnergy, hCross]

end Isomerization
